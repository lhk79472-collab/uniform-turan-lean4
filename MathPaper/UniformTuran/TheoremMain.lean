import MathPaper.UniformTuran.OddWeightOpt
import MathPaper.UniformTuran.StandardTemplateGk
import MathPaper.UniformTuran.MarginalCorrection
import MathPaper.UniformTuran.WindowGluing
import MathPaper.UniformTuran.Section7LocalMain
import MathPaper.UniformTuran.TheoremGeneral
import MathPaper.UniformTuran.OddConstruction
import MathPaper.UniformTuran.Section5SupportReduction
import MathPaper.UniformTuran.Section5Completion
import MathPaper.UniformTuran.Section5DefectBound
import MathPaper.UniformTuran.WeightsExists
import MathPaper.UniformTuran.StatementDefs

/-!
# Theorem 1.1 (`thm:main`)

Proves `thm_main_holds`, matching the statement of `thm_main` in
`Statements.lean`, using only the pre-existing project axioms
`directed_turan_weighted`, `thm_palette`, and `thm_palette_weighted`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Pushforward along a label map and `completedRel` properties -/

/-- Pushforward of a finite probability measure along a map `f : γ → δ`. -/
noncomputable def pushforwardLaw {γ δ : Type*} [Fintype γ] [DecidableEq δ]
    (μ : γ → ℝ) (f : γ → δ) : δ → ℝ :=
  fun y => ∑ a : γ, if f a = y then μ a else 0

lemma pushforwardLaw_nonneg {γ δ : Type*} [Fintype γ] [DecidableEq δ]
    {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (f : γ → δ) (y : δ) :
    0 ≤ pushforwardLaw μ f y := by
  unfold pushforwardLaw
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hμ a; exact le_rfl]

lemma pushforwardLaw_sum {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq δ]
    (μ : γ → ℝ) (f : γ → δ) :
    (∑ y : δ, pushforwardLaw μ f y) = ∑ a : γ, μ a := by
  unfold pushforwardLaw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pushforwardLaw_isProbability {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq δ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (f : γ → δ) :
    IsProbability (pushforwardLaw μ f) :=
  ⟨pushforwardLaw_nonneg hμ.1 f, (pushforwardLaw_sum μ f).trans hμ.2⟩

lemma wordWeight_pushforwardLaw {k : ℕ} {γ δ : Type*} [Fintype γ] [DecidableEq δ]
    (μ : γ → ℝ) (f : γ → δ) (d : Fin k → δ) :
    wordWeight (pushforwardLaw μ f) d
      = ∑ c : Fin k → γ, if (fun i => f (c i)) = d then wordWeight μ c else 0 := by
  unfold wordWeight pushforwardLaw
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : (fun i => f (c i)) = d
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hex : ∃ i : Fin k, f (c i) ≠ d i := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma eventProb_pushforward {k : ℕ} {γ δ : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] (μ : γ → ℝ) (f : γ → δ)
    (Q : (Fin k → δ) → Prop) [DecidablePred Q] :
    eventProb (pushforwardLaw μ f) Q = eventProb μ (fun c => Q (fun i => f (c i))) := by
  unfold eventProb
  calc (∑ d : Fin k → δ, if Q d then wordWeight (pushforwardLaw μ f) d else 0)
      = ∑ d : Fin k → δ, ∑ c : Fin k → γ,
          if Q d then (if (fun i => f (c i)) = d then wordWeight μ c else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        rw [wordWeight_pushforwardLaw]
        by_cases h : Q d
        · simp [h]
        · simp [h]
    _ = ∑ c : Fin k → γ, ∑ d : Fin k → δ,
          if Q d then (if (fun i => f (c i)) = d then wordWeight μ c else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ c : Fin k → γ, if Q (fun i => f (c i)) then wordWeight μ c else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_eq_single (fun i => f (c i))]
        · simp
        · intro d _ hd
          split_ifs with h1 h2
          · exact absurd h2.symm hd
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h

/-- The row vector assigned to a colour `a` by a layer partition `rpart`. -/
def rowOf {m q : ℕ} {γ : Type*} (rpart : Fin m × γ → Fin q) (a : γ) : Fin m → Fin q :=
  fun s => rpart (s, a)

lemma pushforwardLaw_rowOf_isLabelLaw {m q : ℕ} {γ : Type*} [Fintype γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (rpart : Fin m × γ → Fin q) :
    IsLabelLaw (pushforwardLaw μ (rowOf rpart)) :=
  pushforwardLaw_isProbability hμ (rowOf rpart)

lemma mem_completedRel_iff_R_id {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (rpart : Fin m × γ → Fin q) {i j : Fin (m + 1)} (hij : i < j) (a b : γ) :
    (a, b) ∈ completedRel (k := m + 1) rpart i j
      ↔ (rowOf rpart a, rowOf rpart b) ∈ R_id m q i j := by
  rw [mem_completedRel (k := m + 1) rpart hij a b]
  have hij' : i.val < j.val := hij
  rw [R_id, mem_rowGaugePairRelations_iff _ i j hij']
  simp only [rowOf, Pi.one_apply, inv_one, mul_one, Equiv.Perm.coe_one, id_eq]
  exact ne_comm

lemma eventProb_goodWord_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) :
    eventProb (pushforwardLaw μ (rowOf rpart)) (GoodWord (R_id m q))
      = eventProb μ (GoodWord (completedRel (k := m + 1) rpart)) := by
  rw [eventProb_pushforward]
  apply eventProb_congr
  intro c
  unfold GoodWord
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij =>
    (mem_completedRel_iff_R_id rpart hij (c i) (c j)).symm

lemma delta_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) {i j : Fin (m + 1)} (hij : i < j) :
    delta (pushforwardLaw μ (rowOf rpart)) (R_id m q) i j
      = delta μ (completedRel (k := m + 1) rpart) i j := by
  unfold delta
  rw [eventProb_pushforward]
  apply eventProb_congr
  intro c
  unfold BadEdge
  exact not_congr (mem_completedRel_iff_R_id rpart hij (c i) (c j)).symm

lemma totalDelta_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) (h : ℝ) :
    totalDelta (pushforwardLaw μ (rowOf rpart)) (R_id m q) h
      = totalDelta μ (completedRel (k := m + 1) rpart) h := by
  unfold totalDelta
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | mk i j =>
    have hne : i ≠ j := by
      have h := (mem_allEdges (k := m + 1) (e := s(i, j))).mp he
      simpa [Sym2.mk_isDiag_iff] using h
    unfold edgeDelta
    rcases lt_or_gt_of_ne hne with hij | hji
    · simp only [Sym2.lift_mk, if_pos hij, Delta, delta_pushforward μ rpart hij]
    · have hij' : ¬ i < j := not_lt.mpr hji.le
      simp only [Sym2.lift_mk, if_neg hij', Delta, delta_pushforward μ rpart hji]

lemma pGraph_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) (H : SimpleGraph (Fin (m + 1))) :
    pGraph (pushforwardLaw μ (rowOf rpart)) (R_id m q) H
      = pGraph μ (completedRel (k := m + 1) rpart) H := by
  unfold pGraph
  rw [eventProb_pushforward]
  apply eventProb_congr
  intro c
  unfold GraphEvent
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij =>
    forall_congr' fun _ => not_congr (mem_completedRel_iff_R_id rpart hij (c i) (c j)).symm

lemma tau_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) :
    tau (pushforwardLaw μ (rowOf rpart)) (R_id m q)
      = tau μ (completedRel (k := m + 1) rpart) := by
  unfold tau
  exact Finset.sum_congr rfl fun S _ => pGraph_pushforward μ rpart (cliqueOn S)

lemma omega_pushforward {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (rpart : Fin m × γ → Fin q) :
    omega (pushforwardLaw μ (rowOf rpart)) (R_id m q)
      = omega μ (completedRel (k := m + 1) rpart) := by
  unfold omega
  apply Finset.sum_congr rfl
  intro H _
  unfold omegaComponent
  rw [pGraph_pushforward]
  congr 2
  exact Finset.sum_congr rfl fun e _ => pGraph_pushforward μ rpart _

lemma auxLoopless_completedRel {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (rpart : Fin m × γ → Fin q) :
    AuxLoopless (Nat.succ_pos m) (completedRel (k := m + 1) rpart) := by
  intro x hx
  have h := (auxArc_completedRel (k := m + 1) (hk := Nat.succ_pos m) rpart x x).mp hx
  exact h rfl

lemma auxTFree_completedRel {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (rpart : Fin m × γ → Fin q) :
    AuxTFree (Nat.succ_pos m) (completedRel (k := m + 1) rpart) (q + 1) := by
  intro ⟨f, _, hf⟩
  have hinj : Function.Injective (fun i : Fin (q + 1) => rpart (f i)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((auxArc_completedRel (k := m + 1) (hk := Nat.succ_pos m) rpart (f i) (f j)).mp
        (hf i j hlt)) hij
    · exact ((auxArc_completedRel (k := m + 1) (hk := Nat.succ_pos m) rpart (f j) (f i)).mp
        (hf j i hgt)) hij.symm
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

lemma mem_completedRel_of_mem_of_auxArcFree {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {R : PairRelations (m + 1) γ} {μ : γ → ℝ} {rpart : Fin m × γ → Fin q}
    (hfree : AuxArcFreeSupport (hk := Nat.succ_pos m) R μ q rpart)
    {i j : Fin (m + 1)} (hij : i < j) {a b : γ}
    (ha : μ a ≠ 0) (hb : μ b ≠ 0) (hab : (a, b) ∈ R i j) :
    (a, b) ∈ completedRel (k := m + 1) rpart i j := by
  have hk : 0 < m + 1 := Nat.succ_pos m
  have hi : i.val < m := by have := j.isLt; have := hij; simp only [Fin.lt_def] at this; omega
  have hj1 : 1 ≤ j.val := by have := hij; simp only [Fin.lt_def] at this; omega
  have hjm : j.val - 1 < m := by have := j.isLt; omega
  let xi : Fin m := ⟨i.val, hi⟩
  let xj : Fin m := ⟨j.val - 1, hjm⟩
  have hle : xi ≤ xj := by
    simp only [xi, xj, Fin.le_def]
    have := hij; simp only [Fin.lt_def] at this; omega
  have hLP : layerPos hk xi = i := Fin.ext rfl
  have hLS : layerSuccPos hk xj = j := Fin.ext (by simp [layerSuccPos, xj]; omega)
  have harc : AuxArc hk R (xi, b) (xj, a) := by
    unfold AuxArc
    rw [if_pos hle, hLP, hLS]
    exact hab
  have hne : rpart (xi, b) ≠ rpart (xj, a) := fun hsame =>
    hfree (xi, b) (xj, a) hb ha hsame harc
  rw [mem_completedRel (k := m + 1) rpart hij]
  exact Ne.symm hne

lemma fcond_completedRel_le {m q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations (m + 1) γ} {rpart : Fin m × γ → Fin q}
    (hfree : AuxArcFreeSupport (hk := Nat.succ_pos m) R μ q rpart)
    {i j v : Fin (m + 1)} (hij : i < j) (hv : v = i ∨ v = j) {a : γ} (ha : μ a ≠ 0) :
    fcond μ (completedRel (k := m + 1) rpart) i j v a ≤ fcond μ R i j v a := by
  unfold fcond condProb
  rw [if_neg ha, if_neg ha]
  rcases hv with rfl | rfl
  · rw [condWeight_bad_left μ hμ.2 (completedRel (k := m + 1) rpart) (ne_of_lt hij) a,
        condWeight_bad_left μ hμ.2 R (ne_of_lt hij) a]
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : μ y = 0
    · simp [hy]
    · apply mul_le_mul_of_nonneg_left _ (hμ.1 y)
      by_cases hm : (a, y) ∈ R v j
      · rw [if_pos (mem_completedRel_of_mem_of_auxArcFree hfree hij ha hy hm), if_pos hm]
      · rw [if_neg hm]; split_ifs <;> norm_num
  · rw [condWeight_bad_right μ hμ.2 (completedRel (k := m + 1) rpart) (ne_of_lt hij) a,
        condWeight_bad_right μ hμ.2 R (ne_of_lt hij) a]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : μ x = 0
    · simp [hx]
    · apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
      by_cases hm : (x, a) ∈ R i v
      · rw [if_pos (mem_completedRel_of_mem_of_auxArcFree hfree hij hx ha hm), if_pos hm]
      · rw [if_neg hm]; split_ifs <;> norm_num

/-! ### Section 2: Per-palette extraction from near-extremality -/

private noncomputable def sharpC (k : ℕ) : ℝ :=
  3 * (Nat.choose k 4 : ℝ) + 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)

private lemma sharpC_pos {k : ℕ} (hk : 4 ≤ k) : 0 < sharpC k := by
  unfold sharpC
  have h1 : (0 : ℝ) < (Nat.choose k 4 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  positivity

set_option maxHeartbeats 400000 in
private lemma exists_labelLaw_of_palette_gt_Gk {m r : ℕ} (hm : 3 ≤ m)
    (hodd : Odd (r + 1))
    (hqQ : Qk (m + 1) ≤ r + 1)
    (hqbig : 16 * Nk (m + 1) * Lk (m + 1) ≤ ((r + 1 : ℕ) : ℝ))
    (hqlarge : gapConstant (m + 1) (sharpC (m + 1)) < ((r + 1 : ℕ) : ℝ))
    (h2k : 2 * (m + 1) + 3 ≤ r + 1)
    (h1sub : 1 - Gk (m + 1) (r + 1) 1 ≤ (Acoef (m + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹)
    {c : ℕ} (hc : 1 ≤ c) (P : Palette (m + 1) (Fin c))
    (hloop : AuxLoopless (Nat.succ_pos m) (projectionRelations P))
    (hTfree : AuxTFree (Nat.succ_pos m) (projectionRelations P) (r + 2))
    {xstar : ℝ} (hmax_x : IsOddMaximizer (m + 1) (r + 1) xstar)
    (hgt : Gk (m + 1) (r + 1) xstar < P.density) :
    ∃ ν : (Fin m → Fin (r + 1)) → ℝ,
      IsLabelLaw ν ∧
      Gk (m + 1) (r + 1) xstar < eventProb ν (GoodWord (R_id m (r + 1))) ∧
      totalDelta ν (R_id m (r + 1)) ((r + 1 : ℕ) : ℝ)⁻¹
        ≤ 2 * sharpC (m + 1) * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹ ∧
      tau ν (R_id m (r + 1))
        ≤ 2 * sharpC (m + 1) * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹ ∧
      (1 - 8 * Nk (m + 1) * Lk (m + 1) * ((r + 1 : ℕ) : ℝ)⁻¹) * omega ν (R_id m (r + 1))
        ≤ (3 * (Nat.choose (m + 1) 4 : ℝ)) * (((r + 1 : ℕ) : ℝ)⁻¹) ^ 4
          + (3 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Nat.choose (m + 1) 2))
              * (((r + 1 : ℕ) : ℝ)⁻¹) ^ 5 := by
  let k : ℕ := m + 1
  let q : ℕ := r + 1
  have hk4 : 4 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqR
  have hinv_le1 : (q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  let R : PairRelations k (Fin c) := projectionRelations P
  obtain ⟨μ, hμ, hmax, hfcond⟩ := weights_bound_exists hk0 R
  have hd_eq : weightedDensity μ (closurePalette R) = eventProb μ (GoodWord R) :=
    weightedDensity_closurePalette_eq_eventProb μ R
  let unif : Fin c → ℝ := fun _ => (c : ℝ)⁻¹
  have hunif : IsProbability unif := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg c), ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    exact mul_inv_cancel₀ hcR
  have hP_le_d : P.density ≤ eventProb μ (GoodWord R) := by
    calc P.density = weightedDensity unif P := (weightedDensity_uniform P).symm
      _ ≤ weightedDensity unif (closurePalette R) := by
          unfold weightedDensity
          apply Finset.sum_le_sum_of_subset_of_nonneg (allowed_subset_pairClosurePalette P)
          intro w _ _; exact wordWeight_nonneg hunif.1 w
      _ ≤ weightedDensity μ (closurePalette R) := hmax unif hunif
      _ = eventProb μ (GoodWord R) := hd_eq
  have hGk1_le : Gk k q 1 ≤ Gk k q xstar := hmax_x.2 1 zero_le_one
  have hGk1_lt_d : Gk k q 1 < eventProb μ (GoodWord R) := lt_of_le_of_lt hGk1_le (lt_of_lt_of_le hgt hP_le_d)
  set M : ℝ := (k : ℝ) * (1 - eventProb μ (GoodWord R)) with hM_def
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (eventProb_le_one hμ _))
  have h1d_le : 1 - eventProb μ (GoodWord R) ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹ :=
    le_trans (by linarith) h1sub
  have hMle : M ≤ Lk k * (q : ℝ)⁻¹ := by
    rw [hM_def]; unfold Lk
    calc (k : ℝ) * (1 - eventProb μ (GoodWord R))
        ≤ (k : ℝ) * ((Acoef k : ℝ) * (q : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h1d_le (Nat.cast_nonneg k)
      _ = (k : ℝ) * (Acoef k : ℝ) * (q : ℝ)⁻¹ := by ring
  have hM1 : M ≤ 1 := by
    have h8 := eight_Nk_Lk_le_q hqQ
    have hN1 : (1 : ℝ) ≤ Nk k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hL0 : 0 ≤ Lk k := Lk_nonneg k
    have hLq : Lk k * (q : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hqR]; nlinarith
    exact le_trans hMle hLq
  have hfcond' : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin c,
      μ a ≠ 0 → fcond μ R i j v a ≤ M :=
    fun i j v hij hv a ha => hfcond i j v a hij hv ha
  have hhM : (q : ℝ)⁻¹ ≤ M := by
    have hinv := inv_q_le_one_sub_eventProb hk4 hqpos hμ R hloop hTfree hM0 hfcond'
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1d0 : 0 ≤ 1 - eventProb μ (GoodWord R) := sub_nonneg.mpr (eventProb_le_one hμ _)
    calc (q : ℝ)⁻¹ ≤ 1 - eventProb μ (GoodWord R) := hinv
      _ = 1 * (1 - eventProb μ (GoodWord R)) := by ring
      _ ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := mul_le_mul_of_nonneg_right hk1 h1d0
  have ht : 0 ≤ totalDelta μ R (q : ℝ)⁻¹ := by
    have hA0 := layerA0_nonneg hk0 hk2 hqpos hμ R hloop hTfree hM0 hfcond' rfl
    have hA0_le := layerA0_le_two_mul_layerT hk0 hk2 hqpos hμ R hloop hTfree rfl
    have hlayerT := layerT_eq_totalDelta hk0 μ R (q : ℝ)⁻¹
    linarith
  set δsharp : ℝ := (3 * (Nat.choose k 4 : ℝ)) * ((q : ℝ)⁻¹) ^ 4
    + (3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)) * ((q : ℝ)⁻¹) ^ 5
  have hsharp : Bk k q - Gk k q 1 ≤ δsharp := Bk_sub_Gk_one_le_sharp hk4 hodd h2k
  have hδ_le_C : δsharp ≤ sharpC k * ((q : ℝ) ^ 4)⁻¹ := by
    have hpow5 : ((q : ℝ)⁻¹) ^ 5 ≤ ((q : ℝ)⁻¹) ^ 4 :=
      pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
    dsimp [δsharp, sharpC]
    rw [← inv_pow]
    have hpos : 0 ≤ 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2) := by positivity
    nlinarith
  have hd_C : Bk k q - sharpC k * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R) := by linarith
  have hmax_ev : ∀ ν' : Fin c → ℝ, IsProbability ν' →
      eventProb ν' (GoodWord R) ≤ eventProb μ (GoodWord R) := by
    intro ν' hν'
    rw [← weightedDensity_closurePalette_eq_eventProb ν' R, ← hd_eq]
    exact hmax ν' hν'
  obtain ⟨rpart, hfree⟩ :=
    aux_partition_arcFree_of_isMax_large (k := k) (γ := Fin c) (r := r)
      hμ hk4 hqQ hM0 hM1 hMle hhM hfcond' hloop hTfree ht hqbig (sharpC_pos hk4) hd_C hmax_ev hqlarge
  let R' : PairRelations k (Fin c) := completedRel rpart
  have hR_le_R' : eventProb μ (GoodWord R) ≤ eventProb μ (GoodWord R') :=
    eventProb_completedRel_ge hμ.1 R rpart hfree
  have hloop' : AuxLoopless hk0 R' := auxLoopless_completedRel rpart
  have hTfree' : AuxTFree hk0 R' (q + 1) := auxTFree_completedRel rpart
  have hMbound' : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin c,
      μ a ≠ 0 → fcond μ R' i j v a ≤ M := fun i j v hij hv a ha =>
    le_trans (fcond_completedRel_le hμ hfree hij hv ha) (hfcond' i j v hij hv a ha)
  have ht' : 0 ≤ totalDelta μ R' (q : ℝ)⁻¹ := by
    have hA0 := layerA0_nonneg hk0 hk2 hqpos hμ R' hloop' hTfree' hM0 hMbound' rfl
    have hA0_le := layerA0_le_two_mul_layerT hk0 hk2 hqpos hμ R' hloop' hTfree' rfl
    have hlayerT := layerT_eq_totalDelta hk0 μ R' (q : ℝ)⁻¹
    linarith
  have hd_sharp' : Bk k q - δsharp ≤ eventProb μ (GoodWord R') := by linarith
  have hW := defect_weighted_sum_le_complete hμ hk4 hqpos hqQ hM0 hM1 hMle hhM
    hMbound' hloop' hTfree' ht' hd_sharp'
  -- Lower-bound the three coefficients by 1/2 (and omega's by 1 - 8*Nk*Lk/q).
  have hQ : max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k)) ≤ (q : ℝ) := by
    unfold Qk at hqQ; exact Nat.ceil_le.mp hqQ
  have h4U : 4 * Uk k ≤ (q : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hQ)
  have h2V : 2 * Real.sqrt (Vstar k) ≤ (q : ℝ) := le_trans (le_max_right _ _) hQ
  have hUle : Uk k / (q : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hqR]; nlinarith
  have hVle : Vstar k / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    have hVs0 : 0 ≤ Vstar k := Vstar_nonneg hk2
    have hmul : (2 * Real.sqrt (Vstar k)) * (2 * Real.sqrt (Vstar k)) ≤ (q : ℝ) * (q : ℝ) :=
      mul_le_mul h2V h2V (by positivity) hqR.le
    have hs := Real.sq_sqrt hVs0
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]; nlinarith
  have hNM_le : Nk k * M ≤ Nk k * (Lk k * (q : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left hMle (Nk_nonneg k)
  have hNL_le : Nk k * (Lk k * (q : ℝ)⁻¹) ≤ 1 / 16 := by
    calc Nk k * (Lk k * (q : ℝ)⁻¹) = (Nk k * Lk k) / (q : ℝ) := by ring
      _ ≤ 1 / 16 := by rw [div_le_iff₀ hqR]; nlinarith
  have hct : (1 / 2 : ℝ) ≤ 1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2 := by linarith
  have hctau : (1 / 2 : ℝ) ≤ 1 - Nk k * M := by linarith
  have hcomega_L : 1 - 8 * Nk k * Lk k * (q : ℝ)⁻¹ ≤ 1 - 8 * Nk k * M := by linarith
  have hcomega_half : (1 / 2 : ℝ) ≤ 1 - 8 * Nk k * Lk k * (q : ℝ)⁻¹ := by linarith
  have htau0 : 0 ≤ tau μ R' := tau_nonneg hμ.1 R'
  have homega0 : 0 ≤ omega μ R' := omega_nonneg hμ.1 R'
  have hterm_t : (1 / 2 : ℝ) * totalDelta μ R' (q : ℝ)⁻¹
      ≤ (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) * totalDelta μ R' (q : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hct ht'
  have hterm_tau : (1 / 2 : ℝ) * tau μ R' ≤ (1 - Nk k * M) * tau μ R' :=
    mul_le_mul_of_nonneg_right hctau htau0
  have hterm_om1 : (1 - 8 * Nk k * Lk k * (q : ℝ)⁻¹) * omega μ R'
      ≤ (1 - 8 * Nk k * M) * omega μ R' :=
    mul_le_mul_of_nonneg_right hcomega_L homega0
  have hterm_om0 : 0 ≤ (1 - 8 * Nk k * Lk k * (q : ℝ)⁻¹) * omega μ R' :=
    mul_nonneg (by linarith) homega0
  have ht_bd : totalDelta μ R' (q : ℝ)⁻¹ ≤ 2 * sharpC k * ((q : ℝ) ^ 4)⁻¹ := by linarith
  have htau_bd : tau μ R' ≤ 2 * sharpC k * ((q : ℝ) ^ 4)⁻¹ := by linarith
  have homega_bd : (1 - 8 * Nk k * Lk k * (q : ℝ)⁻¹) * omega μ R' ≤ δsharp := by linarith
  -- Push forward along `rowOf rpart` to a label law `ν` on `Fin m → Fin q`.
  let ν : (Fin m → Fin q) → ℝ := pushforwardLaw μ (rowOf rpart)
  refine ⟨ν, pushforwardLaw_rowOf_isLabelLaw hμ rpart, ?_, ?_, ?_, ?_⟩
  · rw [eventProb_goodWord_pushforward]; exact lt_of_lt_of_le (lt_of_lt_of_le hgt hP_le_d) hR_le_R'
  · rw [totalDelta_pushforward]; exact ht_bd
  · rw [tau_pushforward]; exact htau_bd
  · rw [omega_pushforward]; exact homega_bd

/-! ### Section 3: Asymptotic upper bound in the odd case -/

set_option maxHeartbeats 800000 in
private lemma odd_palette_density_le_Gk_of_aux (m : ℕ) (hm : 3 ≤ m) :
    ∃ q0 : ℕ, 2 * (m + 1) + 3 ≤ q0 ∧ ∀ (q : ℕ), Odd q → q0 ≤ q →
      ∀ {c : ℕ} (_hc : 1 ≤ c) (P : Palette (m + 1) (Fin c)),
        AuxLoopless (Nat.succ_pos m) (projectionRelations P) →
        AuxTFree (Nat.succ_pos m) (projectionRelations P) (q + 1) →
        ∀ xstar : ℝ, IsOddMaximizer (m + 1) q xstar →
          P.density ≤ Gk (m + 1) q xstar := by
  let k : ℕ := m + 1
  have hk4 : 4 ≤ k := by omega
  obtain ⟨q0_opt, hq0_opt_ge, hopt⟩ := odd_weight_opt_exists k hk4
  obtain ⟨q0_1sub, _, h1sub⟩ := one_sub_Gk_one_le_Acoef_mul_inv k hk4
  let Qbase : ℕ := max (max (max q0_opt q0_1sub) (Qk k))
    (max (Nat.ceil (16 * Nk k * Lk k)) (Nat.ceil (gapConstant k (sharpC k)) + 1))
  have hQbase_ge_opt : q0_opt ≤ Qbase :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hQbase_ge_1sub : q0_1sub ≤ Qbase :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hQbase_ge_Qk : Qk k ≤ Qbase :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hQbase_ge_16 : Nat.ceil (16 * Nk k * Lk k) ≤ Qbase :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hQbase_ge_gap : Nat.ceil (gapConstant k (sharpC k)) + 1 ≤ Qbase :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hQbase_2k : 2 * k + 3 ≤ Qbase := le_trans hq0_opt_ge hQbase_ge_opt
  -- Prove the assertion directly by contradiction over all `q0 ≥ Qbase`.
  by_contra hnot
  have hcex : ∀ n : ℕ, ∃ (r : ℕ) (c : ℕ) (P : Palette k (Fin c)) (xstar : ℝ),
      Odd (r + 1) ∧ max Qbase n ≤ r + 1 ∧ 1 ≤ c ∧
      AuxLoopless (by omega : 0 < k) (projectionRelations P) ∧
      AuxTFree (by omega : 0 < k) (projectionRelations P) (r + 2) ∧
      IsOddMaximizer k (r + 1) xstar ∧
      Gk k (r + 1) xstar < P.density := by
    intro n
    have hnot_n : ¬ ∀ (q : ℕ), Odd q → max Qbase n ≤ q →
        ∀ {c : ℕ} (_hc : 1 ≤ c) (P : Palette k (Fin c)),
          AuxLoopless (by omega : 0 < k) (projectionRelations P) →
          AuxTFree (by omega : 0 < k) (projectionRelations P) (q + 1) →
          ∀ xstar : ℝ, IsOddMaximizer k q xstar →
            P.density ≤ Gk k q xstar := by
      intro hall
      exact hnot ⟨max Qbase n, le_trans hQbase_2k (le_max_left _ _), hall⟩
    push_neg at hnot_n
    obtain ⟨q, hqodd, hqge, c, hc, P, hloop, hTfree, xstar, hmax_x, hgt⟩ := hnot_n
    have hqpos : 0 < q := by rcases hqodd with ⟨t, ht⟩; omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    exact ⟨r, c, P, xstar, hqodd, hqge, hc, hloop, hTfree, hmax_x, hgt⟩
  choose rseq cseq Pseq xstar hodd_seq hge_seq hc_seq hloop_seq hTfree_seq hmax_seq hgt_seq using hcex
  let qseq : ℕ → ℕ := fun n => rseq n + 1
  have hqodd : ∀ n, Odd (qseq n) := hodd_seq
  have hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n := fun B =>
    ⟨B, fun n hn => le_trans hn (le_trans (le_max_right Qbase n) (hge_seq n))⟩
  have hqpos : ∀ n, 0 < qseq n := fun n => by dsimp [qseq]; omega
  -- Extract label laws `ν n` on `Fin m → Fin (qseq n)` for every `n`.
  have hν_ex : ∀ n, ∃ ν : (Fin m → Fin (qseq n)) → ℝ,
      IsLabelLaw ν ∧
      Gk k (qseq n) (xstar n) < eventProb ν (GoodWord (R_id m (qseq n))) ∧
      totalDelta ν (R_id m (qseq n)) (qseq n : ℝ)⁻¹
        ≤ 2 * sharpC k * ((qseq n : ℝ) ^ 4)⁻¹ ∧
      tau ν (R_id m (qseq n))
        ≤ 2 * sharpC k * ((qseq n : ℝ) ^ 4)⁻¹ ∧
      (1 - 8 * Nk k * Lk k * (qseq n : ℝ)⁻¹) * omega ν (R_id m (qseq n))
        ≤ (3 * (Nat.choose k 4 : ℝ)) * ((qseq n : ℝ)⁻¹) ^ 4
          + (3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2))
              * ((qseq n : ℝ)⁻¹) ^ 5 := by
    intro n
    have hq_Qbase : Qbase ≤ qseq n := le_trans (le_max_left _ _) (hge_seq n)
    have hqQ : Qk k ≤ rseq n + 1 := le_trans hQbase_ge_Qk hq_Qbase
    have hqbig : 16 * Nk k * Lk k ≤ ((rseq n + 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hQbase_ge_16 hq_Qbase)
    have hqlarge : gapConstant k (sharpC k) < ((rseq n + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (gapConstant k (sharpC k))
      have hnat : Nat.ceil (gapConstant k (sharpC k)) + 1 ≤ rseq n + 1 :=
        le_trans hQbase_ge_gap hq_Qbase
      have hnatR : (Nat.ceil (gapConstant k (sharpC k)) : ℝ) + 1 ≤ ((rseq n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h2k : 2 * k + 3 ≤ rseq n + 1 := le_trans hQbase_2k hq_Qbase
    have h1s : 1 - Gk k (rseq n + 1) 1 ≤ (Acoef k : ℝ) * ((rseq n + 1 : ℕ) : ℝ)⁻¹ :=
      h1sub (rseq n + 1) (hodd_seq n) (le_trans hQbase_ge_1sub hq_Qbase)
    exact exists_labelLaw_of_palette_gt_Gk hm (hodd_seq n) hqQ hqbig hqlarge h2k h1s
      (hc_seq n) (Pseq n) (hloop_seq n) (hTfree_seq n) (hmax_seq n) (hgt_seq n)
  choose ν hν hν_gt hν_t hν_tau hν_omega using hν_ex
  -- Marginal deviation bound: `O(q_n⁻⁴)`.
  let Cdev : ℝ := 4 * sharpC k
  have hCdev0 : 0 ≤ Cdev := by dsimp [Cdev]; linarith [sharpC_pos hk4]
  have hdev : ∀ n s, coordinateMarginalDeviationSq (ν n) s
      ≤ Cdev * ((qseq n : ℝ) ^ 4)⁻¹ := by
    intro n s
    have hsingle : coordinateMarginalDeviationSq (ν n) s
        ≤ ∑ t : Fin m, coordinateMarginalDeviationSq (ν n) t :=
      Finset.single_le_sum (fun t _ => labelVectorL2DistSq_nonneg _ _) (Finset.mem_univ s)
    have hsum := sum_coordinateMarginalDeviationSq_le_two_mul_totalDelta (hqpos n) (ν n) (hν n)
    have ht := hν_t n
    dsimp [Cdev]
    linarith
  -- Bound on `q_n^3 * tau (marginalCorrect (ν n)) → 0`.
  have htau_hat : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (qseq n : ℝ) ^ 3 * tau (marginalCorrect (ν n)) (R_id m (qseq n)) < ε := by
    intro ε hε
    let Kτ : ℝ := 2 * sharpC k
      + (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
    have hKpos : 0 < Kτ := by
      dsimp [Kτ]
      have h1 : 0 < 2 * sharpC k := by linarith [sharpC_pos hk4]
      have h2 : 0 ≤ (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2 := by
        positivity
      linarith
    let B : ℕ := max 1 (Nat.ceil ((Kτ / ε) ^ 2) + 1)
    obtain ⟨N, hN⟩ := hqUnbounded B
    refine ⟨N, fun n hn => ?_⟩
    have hqB : B ≤ qseq n := hN n hn
    have hq1 : (1 : ℝ) ≤ (qseq n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hqB
    have hqR : (0 : ℝ) < (qseq n : ℝ) := by linarith
    have hinv_pos : (0 : ℝ) < (qseq n : ℝ)⁻¹ := inv_pos.mpr hqR
    have hinv_le1 : (qseq n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have hsqrt_le_inv : (qseq n : ℝ)⁻¹ ≤ Real.sqrt ((qseq n : ℝ)⁻¹) :=
      calc (qseq n : ℝ)⁻¹
          = Real.sqrt ((qseq n : ℝ)⁻¹ ^ 2) := (Real.sqrt_sq hinv_pos.le).symm
        _ ≤ Real.sqrt ((qseq n : ℝ)⁻¹) :=
            Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_left hinv_pos.le hinv_le1)
    have hsqrt_lt : Real.sqrt ((qseq n : ℝ)⁻¹) < ε / Kτ := by
      have hnat : Nat.ceil ((Kτ / ε) ^ 2) + 1 ≤ qseq n := le_trans (le_max_right _ _) hqB
      have hlt_q : (Kτ / ε) ^ 2 < (qseq n : ℝ) := by
        have h1 := Nat.le_ceil ((Kτ / ε) ^ 2)
        have h2 : (Nat.ceil ((Kτ / ε) ^ 2) : ℝ) + 1 ≤ (qseq n : ℝ) := by exact_mod_cast hnat
        linarith
      have hinv_lt : (qseq n : ℝ)⁻¹ < (ε / Kτ) ^ 2 := by
        have hpos1 : 0 < (Kτ / ε) ^ 2 := by positivity
        calc (qseq n : ℝ)⁻¹ < ((Kτ / ε) ^ 2)⁻¹ := inv_strictAnti₀ hpos1 hlt_q
          _ = (ε / Kτ) ^ 2 := by rw [← inv_pow, inv_div]
      calc Real.sqrt ((qseq n : ℝ)⁻¹) < Real.sqrt ((ε / Kτ) ^ 2) :=
            Real.sqrt_lt_sqrt hinv_pos.le hinv_lt
        _ = ε / Kτ := Real.sqrt_sq (div_pos hε hKpos).le
    have habs := abs_tau_marginalCorrect_sub_le (hqpos n) (hν n) hCdev0 (hdev n)
    have hsub_le : tau (marginalCorrect (ν n)) (R_id m (qseq n)) - tau (ν n) (R_id m (qseq n))
        ≤ (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
            * ((qseq n : ℝ)⁻¹) ^ 3 * Real.sqrt ((qseq n : ℝ)⁻¹) := by
      have h1 : (1 + Real.sqrt Cdev * (qseq n : ℝ)⁻¹) ^ 2 ≤ (1 + Real.sqrt Cdev) ^ 2 := by
        have hsc : 0 ≤ Real.sqrt Cdev := Real.sqrt_nonneg _
        have hle : 1 + Real.sqrt Cdev * (qseq n : ℝ)⁻¹ ≤ 1 + Real.sqrt Cdev := by
          linarith [mul_le_of_le_one_right hsc hinv_le1]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hdiff : tau (marginalCorrect (ν n)) (R_id m (qseq n)) - tau (ν n) (R_id m (qseq n))
          ≤ |tau (ν n) (R_id m (qseq n)) - tau (marginalCorrect (ν n)) (R_id m (qseq n))| := by
        rw [abs_sub_comm]; exact le_abs_self _
      refine hdiff.trans (habs.trans ?_)
      have hpos1 : 0 ≤ 3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev := by positivity
      have hpos2 : 0 ≤ ((qseq n : ℝ)⁻¹) ^ 3 * Real.sqrt ((qseq n : ℝ)⁻¹) := by positivity
      have hmul1 : (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev)
            * (1 + Real.sqrt Cdev * (qseq n : ℝ)⁻¹) ^ 2
          ≤ (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hpos1
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 hpos2
      simpa only [mul_assoc] using hmul2
    have htau_q3 : (qseq n : ℝ) ^ 3 * tau (ν n) (R_id m (qseq n))
        ≤ 2 * sharpC k * (qseq n : ℝ)⁻¹ := by
      have h := mul_le_mul_of_nonneg_left (hν_tau n) (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 3)
      have hrew : (qseq n : ℝ) ^ 3 * (2 * sharpC k * ((qseq n : ℝ) ^ 4)⁻¹)
          = 2 * sharpC k * (qseq n : ℝ)⁻¹ := by field_simp [hqR.ne']
      exact h.trans_eq hrew
    have hsub_q3 : (qseq n : ℝ) ^ 3 * (tau (marginalCorrect (ν n)) (R_id m (qseq n)) - tau (ν n) (R_id m (qseq n)))
        ≤ (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
            * Real.sqrt ((qseq n : ℝ)⁻¹) := by
      have h := mul_le_mul_of_nonneg_left hsub_le (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 3)
      have hrew : (qseq n : ℝ) ^ 3 * ((3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev)
          * (1 + Real.sqrt Cdev) ^ 2 * ((qseq n : ℝ)⁻¹) ^ 3 * Real.sqrt ((qseq n : ℝ)⁻¹))
          = (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
              * Real.sqrt ((qseq n : ℝ)⁻¹) := by field_simp [hqR.ne']
      exact h.trans_eq hrew
    calc (qseq n : ℝ) ^ 3 * tau (marginalCorrect (ν n)) (R_id m (qseq n))
        = (qseq n : ℝ) ^ 3 * tau (ν n) (R_id m (qseq n))
            + (qseq n : ℝ) ^ 3 * (tau (marginalCorrect (ν n)) (R_id m (qseq n)) - tau (ν n) (R_id m (qseq n))) := by ring
      _ ≤ 2 * sharpC k * (qseq n : ℝ)⁻¹
            + (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
                * Real.sqrt ((qseq n : ℝ)⁻¹) := add_le_add htau_q3 hsub_q3
      _ ≤ 2 * sharpC k * Real.sqrt ((qseq n : ℝ)⁻¹)
            + (3 * (Nat.choose k 3 : ℝ) * (m : ℝ) * Real.sqrt Cdev) * (1 + Real.sqrt Cdev) ^ 2
                * Real.sqrt ((qseq n : ℝ)⁻¹) := by
          have := mul_le_mul_of_nonneg_left hsqrt_le_inv (by linarith [sharpC_pos hk4] : (0 : ℝ) ≤ 2 * sharpC k)
          linarith
      _ = Kτ * Real.sqrt ((qseq n : ℝ)⁻¹) := by dsimp [Kτ]; ring
      _ < Kτ * (ε / Kτ) := mul_lt_mul_of_pos_left hsqrt_lt hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  -- Bound on `q_n^4 * omega (marginalCorrect (ν n)) ≤ 3 * C(m+1, 4) + ε`.
  have homega_hat : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (qseq n : ℝ) ^ 4 * omega (marginalCorrect (ν n)) (R_id m (qseq n))
        ≤ 3 * (Nat.choose (m + 1) 4 : ℝ) + ε := by
    intro ε hε
    let K5 : ℝ := 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)
    let K8 : ℝ := 8 * Nk k * Lk k
    let Kω_err : ℝ := (8 * ((fourCycles k).card : ℝ) * (m : ℝ) * Real.sqrt Cdev)
      * (1 + Real.sqrt Cdev) ^ 3
    let Kω : ℝ := 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) + Kω_err + 1
    have hK50 : 0 ≤ K5 := by positivity
    have hK80 : 0 ≤ K8 := by
      dsimp [K8]; exact mul_nonneg (mul_nonneg (by norm_num) (Nk_nonneg k)) (Lk_nonneg k)
    have hKerr0 : 0 ≤ Kω_err := by positivity
    have hKω_pos : 0 < Kω := by dsimp [Kω]; positivity
    let B : ℕ := max Qbase (Nat.ceil ((Kω / ε) ^ 2) + 1)
    obtain ⟨N, hN⟩ := hqUnbounded B
    refine ⟨N, fun n hn => ?_⟩
    have hqB : B ≤ qseq n := hN n hn
    have hq_Qbase : Qbase ≤ qseq n := le_trans (le_max_left _ _) hqB
    have hqR : (0 : ℝ) < (qseq n : ℝ) := by exact_mod_cast hqpos n
    have hq1 : (1 : ℝ) ≤ (qseq n : ℝ) := by exact_mod_cast (by have := hqpos n; omega : 1 ≤ qseq n)
    have hinv_pos : (0 : ℝ) < (qseq n : ℝ)⁻¹ := inv_pos.mpr hqR
    have hinv_le1 : (qseq n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have hsqrt_le_inv : (qseq n : ℝ)⁻¹ ≤ Real.sqrt ((qseq n : ℝ)⁻¹) :=
      calc (qseq n : ℝ)⁻¹
          = Real.sqrt ((qseq n : ℝ)⁻¹ ^ 2) := (Real.sqrt_sq hinv_pos.le).symm
        _ ≤ Real.sqrt ((qseq n : ℝ)⁻¹) :=
            Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_left hinv_pos.le hinv_le1)
    have hsqrt_lt : Real.sqrt ((qseq n : ℝ)⁻¹) < ε / Kω := by
      have hnat : Nat.ceil ((Kω / ε) ^ 2) + 1 ≤ qseq n := le_trans (le_max_right _ _) hqB
      have hlt_q : (Kω / ε) ^ 2 < (qseq n : ℝ) := by
        have h1 := Nat.le_ceil ((Kω / ε) ^ 2)
        have h2 : (Nat.ceil ((Kω / ε) ^ 2) : ℝ) + 1 ≤ (qseq n : ℝ) := by exact_mod_cast hnat
        linarith
      have hinv_lt : (qseq n : ℝ)⁻¹ < (ε / Kω) ^ 2 := by
        calc (qseq n : ℝ)⁻¹ < ((Kω / ε) ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hlt_q
          _ = (ε / Kω) ^ 2 := by rw [← inv_pow, inv_div]
      calc Real.sqrt ((qseq n : ℝ)⁻¹) < Real.sqrt ((ε / Kω) ^ 2) :=
            Real.sqrt_lt_sqrt hinv_pos.le hinv_lt
        _ = ε / Kω := Real.sqrt_sq (div_pos hε hKω_pos).le
    have h16 : 16 * Nk k * Lk k ≤ (qseq n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hQbase_ge_16 hq_Qbase)
    have hK8_le : K8 * (qseq n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hqR]; dsimp [K8]; linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - K8 * (qseq n : ℝ)⁻¹ := by linarith
    -- Multiply `hν_omega n` by `q_n^4`.
    have hq4_om : (1 - K8 * (qseq n : ℝ)⁻¹) * ((qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n)))
        ≤ 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := by
      have h := mul_le_mul_of_nonneg_left (hν_omega n) (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 4)
      have hrew : (qseq n : ℝ) ^ 4 * ((3 * (Nat.choose k 4 : ℝ)) * ((qseq n : ℝ)⁻¹) ^ 4
          + K5 * ((qseq n : ℝ)⁻¹) ^ 5)
          = 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := by field_simp [hqR.ne']
      have h' : (qseq n : ℝ) ^ 4 * ((1 - K8 * (qseq n : ℝ)⁻¹) * omega (ν n) (R_id m (qseq n)))
          ≤ 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := h.trans_eq hrew
      calc (1 - K8 * (qseq n : ℝ)⁻¹) * ((qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n)))
          = (qseq n : ℝ) ^ 4 * ((1 - K8 * (qseq n : ℝ)⁻¹) * omega (ν n) (R_id m (qseq n))) := by ring
        _ ≤ 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := h'
    have homega_q4 : (qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n))
        ≤ 3 * (Nat.choose k 4 : ℝ) + 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹ := by
      have hpos_rhs : 0 ≤ K5 + K8 * (3 * (Nat.choose k 4 : ℝ)) := by positivity
      have h1 : (1 - K8 * (qseq n : ℝ)⁻¹)
          * ((qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ))
          ≤ (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹ := by linarith
      have h2 : (1 / 2 : ℝ) * ((qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ))
          ≤ (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹ := by
        by_cases hneg : (qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ) ≤ 0
        · linarith [mul_nonneg hpos_rhs hinv_pos.le]
        · push_neg at hneg
          exact (mul_le_mul_of_nonneg_right hhalf hneg.le).trans h1
      linarith
    have habs := abs_omega_marginalCorrect_sub_le (hqpos n) (hν n) hCdev0 (hdev n)
    have hsub_q4 : (qseq n : ℝ) ^ 4
          * (omega (marginalCorrect (ν n)) (R_id m (qseq n)) - omega (ν n) (R_id m (qseq n)))
        ≤ Kω_err * Real.sqrt ((qseq n : ℝ)⁻¹) := by
      have h1 : (1 + Real.sqrt Cdev * (qseq n : ℝ)⁻¹) ^ 3 ≤ (1 + Real.sqrt Cdev) ^ 3 := by
        have hsc : 0 ≤ Real.sqrt Cdev := Real.sqrt_nonneg _
        have hle : 1 + Real.sqrt Cdev * (qseq n : ℝ)⁻¹ ≤ 1 + Real.sqrt Cdev := by nlinarith
        exact pow_le_pow_left₀ (by positivity) hle 3
      have hdiff : omega (marginalCorrect (ν n)) (R_id m (qseq n)) - omega (ν n) (R_id m (qseq n))
          ≤ |omega (ν n) (R_id m (qseq n)) - omega (marginalCorrect (ν n)) (R_id m (qseq n))| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hsub_le : omega (marginalCorrect (ν n)) (R_id m (qseq n)) - omega (ν n) (R_id m (qseq n))
          ≤ Kω_err * ((qseq n : ℝ)⁻¹) ^ 4 * Real.sqrt ((qseq n : ℝ)⁻¹) := by
        refine hdiff.trans (habs.trans ?_)
        dsimp [Kω_err]
        have hp1 : 0 ≤ 8 * ((fourCycles k).card : ℝ) * (m : ℝ) * Real.sqrt Cdev := by positivity
        have hp2 : 0 ≤ ((qseq n : ℝ)⁻¹) ^ 4 * Real.sqrt ((qseq n : ℝ)⁻¹) := by positivity
        have hm1 := mul_le_mul_of_nonneg_left h1 hp1
        have hm2 := mul_le_mul_of_nonneg_right hm1 hp2
        simpa only [mul_assoc] using hm2
      have h := mul_le_mul_of_nonneg_left hsub_le (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 4)
      have hrew : (qseq n : ℝ) ^ 4 * (Kω_err * ((qseq n : ℝ)⁻¹) ^ 4 * Real.sqrt ((qseq n : ℝ)⁻¹))
          = Kω_err * Real.sqrt ((qseq n : ℝ)⁻¹) := by field_simp [hqR.ne']
      exact h.trans_eq hrew
    have hKpos_coeff : 0 ≤ 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) := by positivity
    calc (qseq n : ℝ) ^ 4 * omega (marginalCorrect (ν n)) (R_id m (qseq n))
        = (qseq n : ℝ) ^ 4 * omega (ν n) (R_id m (qseq n))
            + (qseq n : ℝ) ^ 4 * (omega (marginalCorrect (ν n)) (R_id m (qseq n)) - omega (ν n) (R_id m (qseq n))) := by ring
      _ ≤ 3 * (Nat.choose k 4 : ℝ)
            + 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹
            + Kω_err * Real.sqrt ((qseq n : ℝ)⁻¹) := by linarith
      _ ≤ 3 * (Nat.choose k 4 : ℝ)
            + 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * Real.sqrt ((qseq n : ℝ)⁻¹)
            + Kω_err * Real.sqrt ((qseq n : ℝ)⁻¹) := by
          have := mul_le_mul_of_nonneg_left hsqrt_le_inv hKpos_coeff
          linarith
      _ ≤ 3 * (Nat.choose k 4 : ℝ) + Kω * Real.sqrt ((qseq n : ℝ)⁻¹) := by
          dsimp [Kω]; linarith [Real.sqrt_nonneg ((qseq n : ℝ)⁻¹)]
      _ ≤ 3 * (Nat.choose k 4 : ℝ) + Kω * (ε / Kω) := by
          linarith [mul_le_mul_of_nonneg_left hsqrt_lt.le hKω_pos.le]
      _ = 3 * (Nat.choose (m + 1) 4 : ℝ) + ε := by
          rw [mul_div_cancel₀ ε hKω_pos.ne']
  -- Apply Bridge 3 (`exists_standardTemplateChain_of_seq`).
  obtain ⟨N0, pseq, Pseq, hgood_seq, hchain_seq, hRsmall_seq⟩ :=
    exists_standardTemplateChain_of_seq hm qseq hqodd hqUnbounded ν hν Cdev hCdev0 hdev htau_hat homega_hat
  -- Shift by `N0` and apply Lemma 8.1 (`standardTemplateLocalComparisonTarget_holds`).
  let q' : ℕ → ℕ := fun n => qseq (n + N0)
  let p' : ∀ n, Equiv.Perm (Fin (q' n)) := fun n => pseq (n + N0)
  let P' : ∀ n, Fin m → Equiv.Perm (Fin (q' n)) := fun n => Pseq (n + N0)
  let μ' : ∀ n, (Fin m → Fin (q' n)) → ℝ := fun n => gaugeLaw (P' n) (ν (n + N0))
  let E' : ∀ n, Finset (Fin (q' n)) := fun n => standardExceptional (p' n)
  have hlocal := standardTemplateLocalComparisonTarget_holds m hm q'
    (fun n => hqodd (n + N0))
    (fun B => let ⟨N, hN⟩ := hqUnbounded B; ⟨N, fun n hn => hN (n + N0) (by omega)⟩)
    p' P' μ' E'
    (fun n => hgood_seq (n + N0) (by omega))
    (fun n => hchain_seq (n + N0) (by omega))
    (fun n => gaugeLaw_isLabelLaw (P' n) (hν (n + N0)))
    (fun _ => rfl)
    ⟨Cdev, hCdev0, fun n s => by
      dsimp [μ']; rw [coordinateMarginalDeviationSq_gaugeLaw]; exact hdev (n + N0) s⟩
    (fun ε hε => let ⟨N, hN⟩ := hRsmall_seq ε hε; ⟨N, fun n hn => hN (n + N0) (by omega)⟩)
    (1 / 4 : ℝ) (by norm_num)
  obtain ⟨N1, hN1⟩ := hlocal
  have hloc := hN1 N1 le_rfl
  set idx : ℕ := N1 + N0
  have hμ'_law : IsLabelLaw (μ' N1) := gaugeLaw_isLabelLaw (P' N1) (hν idx)
  have hq_idx_Qbase : Qbase ≤ qseq idx := le_trans (le_max_left _ _) (hge_seq idx)
  have hq_idx_2k : 2 * k + 3 ≤ qseq idx := le_trans hQbase_2k hq_idx_Qbase
  have h3k_idx : 3 * (k : ℝ) / (3 : ℝ) ^ k ≤ Gk k (qseq idx) 1 :=
    (hopt (qseq idx) (le_trans hQbase_ge_opt hq_idx_Qbase)).1
  have hGk_ub : rowGaugeDensity (P' N1)
        (constantRowLaw (m := m) (groupAverageVector (averageLabelMarginal (μ' N1)) (E' N1)))
      ≤ Gk k (qseq idx) (xstar idx) :=
    rowGaugeDensity_constantRowLaw_groupAverage_le_Gk (m := m) (q := q' N1)
      (by omega : 0 < m)
      (by
        have h : 2 * (m + 1) + 3 ≤ qseq idx := hq_idx_2k
        change 3 < qseq (N1 + N0)
        change 2 * (m + 1) + 3 ≤ qseq (N1 + N0) at h
        omega)
      (by
        have h : 2 * (m + 1) + 3 ≤ qseq idx := hq_idx_2k
        change 2 * (m + 1) ≤ qseq (N1 + N0) - 3
        change 2 * (m + 1) + 3 ≤ qseq (N1 + N0) at h
        omega)
      (hgood_seq idx (by omega)) (hchain_seq idx (by omega))
      (fun a => hμ'_law.averageLabelMarginal_nonneg a)
      (hμ'_law.averageLabelMarginal_sum (by omega : 0 < m))
      (hmax_seq idx) h3k_idx
  have hX0_nn : 0 ≤ paperX0 (μ' N1) (E' N1) := paperX0_nonneg _ _
  have hR_nn : 0 ≤ ((q' N1 : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μ' N1) :=
    mul_nonneg (by positivity) hμ'_law.nonconstantRowMass_nonneg
  have hloc_drop : rowGaugeDensity (P' N1) (μ' N1) ≤ Gk k (qseq idx) (xstar idx) := by
    linarith [hloc, hGk_ub, hX0_nn, hR_nn]
  have hlhs : rowGaugeDensity (P' N1) (μ' N1) = eventProb (ν idx) (GoodWord (R_id m (qseq idx))) :=
    rowGaugeDensity_gaugeLaw (P' N1) (ν idx)
  linarith [hν_gt idx, hlhs, hloc_drop]

/-! ### Section 4: Theorem 1.1 (`thm_main_holds`) -/

/-- **Theorem 1.1** (`thm:main` of the paper). -/
theorem thm_main_holds (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F →
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) ∧
        (Odd (qOf F) →
          ∃ xstar : ℝ,
            IsOddMaximizer k (qOf F) xstar ∧
            xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
            stationaryEquation k (qOf F) xstar ∧
            uniformTuránDensity k (suspension F k) = Gk k (qOf F) xstar ∧
            (∀ x : ℝ, x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
              stationaryEquation k (qOf F) x → x = xstar) ∧
            (∀ x : ℝ, 0 ≤ x → Gk k (qOf F) x = Gk k (qOf F) xstar → x = xstar)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 3 ≤ m := by omega
  obtain ⟨q0_opt, _, hopt⟩ := odd_weight_opt_exists (m + 1) hk
  obtain ⟨q0_odd, hq0_odd_ge, hodd_ub⟩ := odd_palette_density_le_Gk_of_aux m hm
  let q0 : ℕ := max (max q0_opt q0_odd) (Qk (m + 1))
  refine ⟨q0, fun {β} _ _ F hedge hq => ?_⟩
  have hq_opt : q0_opt ≤ qOf F := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hq_odd : q0_odd ≤ qOf F := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hq_Qk : Qk (m + 1) ≤ qOf F := le_trans (le_max_right _ _) hq
  refine ⟨fun hEven => (thm_general_holds (m + 1) hk F hedge hq_Qk).2 hEven, fun hOdd => ?_⟩
  obtain ⟨_, xstar, hmax, hIcc, hstat, huniq_stat, huniq_max⟩ := hopt (qOf F) hq_opt
  refine ⟨xstar, hmax, hIcc, hstat, ?_, huniq_stat, huniq_max⟩
  haveI : Nonempty β := by rcases hedge with ⟨u0, _, _⟩; exact ⟨u0⟩
  have hq_2k : 2 * (m + 1) + 3 ≤ qOf F := le_trans hq0_odd_ge hq_odd
  have hqpos : 0 < qOf F := by omega
  have hcol : F.Colorable (qOf F + 1) := colorable_qOf_succ F hedge
  have hlb : Gk (m + 1) (qOf F) xstar ≤ uniformTuránDensity (m + 1) (suspension F (m + 1)) :=
    odd_lower_bound_of_odd hk hOdd hq_2k xstar hmax.1 F (not_colorable_of_qOf_eq F hqpos rfl)
  have hub : uniformTuránDensity (m + 1) (suspension F (m + 1)) ≤ Gk (m + 1) (qOf F) xstar := by
    rw [thm_palette (by omega : 3 ≤ m + 1) (suspension F (m + 1))
      (suspension_isKUniform F (m + 1) (by omega : 2 ≤ m + 1))]
    unfold paletteSup
    apply csSup_le
    · refine ⟨(⟨∅⟩ : Palette (m + 1) (Fin 1)).density, 1, le_rfl, ⟨∅⟩,
        emptyPalette_admissible (by omega : 2 ≤ m + 1) F hedge, rfl⟩
    · rintro r ⟨c, hc, P, hP, rfl⟩
      have hloop : AuxLoopless (by omega : 0 < m + 1) (projectionRelations P) :=
        auxLoopless_of_admissible (by omega : 0 < m + 1) P F hP
      have hTfree : AuxTFree (by omega : 0 < m + 1) (projectionRelations P) (qOf F + 1) :=
        auxTFree_of_admissible (by omega : 2 ≤ m + 1) P F hP hcol
      exact hodd_ub (qOf F) hOdd hq_odd hc P hloop hTfree xstar hmax
  exact le_antisymm hub hlb

end UniformTuran
