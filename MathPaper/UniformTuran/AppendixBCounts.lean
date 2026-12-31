import MathPaper.UniformTuran.StatementDefs
import MathPaper.UniformTuran.Counting
import MathPaper.UniformTuran.Construction
import MathPaper.UniformTuran.OddConstruction
import Mathlib.Data.Fintype.Perm

/-!
# Appendix B: Further counts for small parameters

Formalizes all three subsections of Appendix B (`sec:counts`):
- **B.1 (`appendixB1_perm_count`, `appendixB1_even_max`, `appendixB1_odd_max`)**:
  exact word count `q^4 - 6q^3 + 15q^2 - 16q + fix(p*t) + fix(p⁻¹*t) + κ(p,t)`
  for derangements `p, t : Equiv.Perm (Fin q)`, with exact maxima `3q` (even `q`)
  and `3q - 3` (odd `q ≥ 3`) and attainment.
- **B.2 (`appendixB2_cyclic_shift`, `appendixB2_ordinary_shift`)**:
  cyclic shift count `q^4 - 6q^3 + 15q^2 - 14q` (`q ≥ 3`) and ordinary integer
  shift count `0` (`q = 1`) / `q^4 - 6q^3 + 19q^2 - 32q + 22` (`q ≥ 2`, `eq:linearcount`).
- **B.3 (`appendixB3_k5_q4_check`)**:
  exact finite permutation check over all `(4!)^3 = 13824` triples `(L1, L2, L3)` of
  `Equiv.Perm (Fin 4)` via `S_4`-conjugation reduction to the 5 conjugacy classes of `L1`
  and pure-kernel `decide` (zero `native_decide`).
-/

namespace UniformTuran

open Finset

/-! ### Shared 6-event inclusion-exclusion helper -/

private lemma card_avoid_all_six {α : Type*} [Fintype α] [DecidableEq α]
    (E : Fin 6 → Finset α) :
    ((Finset.univ.filter (fun w : α => ∀ i : Fin 6, w ∉ E i)).card : ℤ)
      = ∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card *
          ((Finset.univ.filter (fun w : α => ∀ i ∈ S, w ∈ E i)).card : ℤ) := by
  have hrhs : ∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card *
        ((Finset.univ.filter (fun w : α => ∀ i ∈ S, w ∈ E i)).card : ℤ)
      = ∑ w : α, ∑ S : Finset (Fin 6),
          if ∀ i ∈ S, w ∈ E i then (-1 : ℤ) ^ S.card else 0 := by
    have h1 : ∀ S : Finset (Fin 6),
        (-1 : ℤ) ^ S.card * ((Finset.univ.filter (fun w : α => ∀ i ∈ S, w ∈ E i)).card : ℤ)
        = ∑ w : α, if ∀ i ∈ S, w ∈ E i then (-1 : ℤ) ^ S.card else 0 := by
      intro S
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hrhs]
  have hlhs : ((Finset.univ.filter (fun w : α => ∀ i : Fin 6, w ∉ E i)).card : ℤ)
      = ∑ w : α, if ∀ i : Fin 6, w ∉ E i then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs]
  apply Finset.sum_congr rfl
  intro w _
  let B : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => w ∈ E i)
  have hsub : (∑ S : Finset (Fin 6), if ∀ i ∈ S, w ∈ E i then (-1 : ℤ) ^ S.card else 0)
      = ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card := by
    rw [← Finset.sum_filter]
    congr 1; ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, B]
    exact ⟨fun h i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩,
      fun h i hi => (Finset.mem_filter.mp (h hi)).2⟩
  rw [hsub]
  have hbin : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = (if B = ∅ then (1 : ℤ) else 0) := by
    by_cases hB : B = ∅
    · rw [hB]; simp
    · rw [if_neg hB]
      have hcard_pos : 0 < B.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hB)
      have hpow : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = ((-1 : ℤ) + 1) ^ B.card := by
        rw [add_pow]
        simp only [one_pow, mul_one]
        rw [Finset.sum_powerset_apply_card (f := fun n => (-1 : ℤ) ^ n)]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hpow, neg_add_cancel, zero_pow (by omega)]
  rw [hbin]
  by_cases hall : ∀ i : Fin 6, w ∉ E i
  · have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hall i (Finset.mem_filter.mp hi).2
    simp [hall, hBe]
  · have hBne : B ≠ ∅ := by
      intro hBe; apply hall; intro i hi
      have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hBe] at this; exact Finset.notMem_empty i this
    simp [hall, hBne]

/-! ### Section B.1: Uniform permutation laws -/

/-- Allowed 4-tuples `(a, b, c, d) ∈ (Fin q)^4` for the uniform permutation law with
derangements `p, t`: `a ≠ b, b ≠ c, c ≠ d, p a ≠ c, t b ≠ d, p (t a) ≠ d`. -/
def permAllowedWords (q : ℕ) (p t : Equiv.Perm (Fin q)) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter fun w =>
    w 0 ≠ w 1 ∧ w 1 ≠ w 2 ∧ w 2 ≠ w 3 ∧
    p (w 0) ≠ w 2 ∧ t (w 1) ≠ w 3 ∧ p (t (w 0)) ≠ w 3

/-- Number of fixed points of a permutation `σ` on `Fin q`. -/
def fixCount {q : ℕ} (σ : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter fun x : Fin q => σ x = x).card

/-- Commutation count `κ(p, t) = |{z : p (t z) = t (p z)}|`. -/
def commCount {q : ℕ} (p t : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter fun z : Fin q => p (t z) = t (p z)).card

private def permBadEvent {q : ℕ} (p t : Equiv.Perm (Fin q)) (i : Fin 6) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter fun w =>
    if i = 0 then w 0 = w 1
    else if i = 1 then w 1 = w 2
    else if i = 2 then w 2 = w 3
    else if i = 3 then p (w 0) = w 2
    else if i = 4 then t (w 1) = w 3
    else p (t (w 0)) = w 3

private lemma card_perm_fix1 {q : ℕ} (f : Fin q → Fin q)
    (P : (Fin 4 → Fin q) → Prop) [DecidablePred P]
    (i0 i1 i2 i3 : Fin 4) (hnd : [i0, i1, i2, i3].Nodup)
    (hiff : ∀ w, P w ↔ f (w i0) = w i1) :
    (Finset.univ.filter P).card = q ^ 3 := by
  have h1 : ∀ w, P w ↔ w i1 = f (w i0) := fun w => (hiff w).trans eq_comm
  refine (Finset.card_bij (fun (g : Fin 3 → Fin q) _ =>
      fun j : Fin 4 =>
        if j = i0 then g 0
        else if j = i1 then f (g 0)
        else if j = i2 then g 1
        else g 2) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    simp [Ne.symm hnd.1.1]
  · intro g1 _ g2 _ hEq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    ext k; fin_cases k
    · exact congrArg Fin.val (by simpa using congrFun hEq i0)
    · exact congrArg Fin.val (by simpa [Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1] using congrFun hEq i2)
    · exact congrArg Fin.val (by simpa [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1] using congrFun hEq i3)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1] at hw
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    refine ⟨![w i0, w i2, w i3], Finset.mem_univ _, ?_⟩
    funext j
    have hcov : j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 := by
      have : ({i0, i1, i2, i3} : Finset (Fin 4)).card = 4 := by
        simp [Finset.card_insert_of_notMem, hnd.1.1, hnd.1.2.1, hnd.1.2.2,
          hnd.2.1.1, hnd.2.1.2, hnd.2.2.1]
      have hu : ({i0, i1, i2, i3} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp [this])
      have hm : j ∈ ({i0, i1, i2, i3} : Finset (Fin 4)) := by rw [hu]; simp
      simpa using hm
    rcases hcov with rfl | rfl | rfl | rfl
    · simp
    · simp [Ne.symm hnd.1.1, hw]
    · simp [Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1]
    · simp [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1]

private lemma card_perm_fix2 {q : ℕ}
    (P : (Fin 4 → Fin q) → Prop) [DecidablePred P]
    (e : (Fin q × Fin q) ≃ {w : Fin 4 → Fin q // P w}) :
    (Finset.univ.filter P).card = q ^ 2 := by
  have h1 : (Finset.univ.filter P).card = Fintype.card {w : Fin 4 → Fin q // P w} := by
    rw [Fintype.card_subtype]
  rw [h1, ← Fintype.card_congr e]; simp [sq]

private lemma card_perm_fix3 {q : ℕ}
    (P : (Fin 4 → Fin q) → Prop) [DecidablePred P]
    (e : Fin q ≃ {w : Fin 4 → Fin q // P w}) :
    (Finset.univ.filter P).card = q := by
  have h1 : (Finset.univ.filter P).card = Fintype.card {w : Fin 4 → Fin q // P w} := by
    rw [Fintype.card_subtype]
  rw [h1, ← Fintype.card_congr e]; simp

private lemma card_perm_tree {q : ℕ} (p t : Equiv.Perm (Fin q))
    (T : Finset (Fin 6)) (hTc : T.card = 3)
    (hTtf : ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
               ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T)) :
    (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ j ∈ T, w ∈ permBadEvent p t j)).card = q := by
  have hcases :
      T = {0, 1, 2} ∨ T = {0, 1, 4} ∨ T = {0, 1, 5} ∨ T = {0, 2, 3} ∨
      T = {0, 2, 4} ∨ T = {0, 2, 5} ∨ T = {0, 3, 4} ∨ T = {0, 3, 5} ∨
      T = {1, 2, 3} ∨ T = {1, 2, 5} ∨ T = {1, 3, 4} ∨ T = {1, 3, 5} ∨
      T = {1, 4, 5} ∨ T = {2, 3, 4} ∨ T = {2, 4, 5} ∨ T = {3, 4, 5} := by
    have haux : ∀ S : Finset (Fin 6), S.card = 3 →
        ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
           ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) →
        S = {0, 1, 2} ∨ S = {0, 1, 4} ∨ S = {0, 1, 5} ∨ S = {0, 2, 3} ∨
        S = {0, 2, 4} ∨ S = {0, 2, 5} ∨ S = {0, 3, 4} ∨ S = {0, 3, 5} ∨
        S = {1, 2, 3} ∨ S = {1, 2, 5} ∨ S = {1, 3, 4} ∨ S = {1, 3, 5} ∨
        S = {1, 4, 5} ∨ S = {2, 3, 4} ∨ S = {2, 4, 5} ∨ S = {3, 4, 5} := by decide
    exact haux T hTc hTtf
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, x, x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h12, h23⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h01.trans h12 | exact (h01.trans h12).trans h23)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, x, t x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h12, h13⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h01.trans h12 | (dsimp; rw [h01]; exact h13))))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, x, p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h12, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h01.trans h12 | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, p x, p x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h23, h02⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h02 | exact h02.trans h23)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, t x, t x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h23, h13⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | (dsimp; rw [h01]; exact h13.trans h23.symm) | (dsimp; rw [h01]; exact h13))))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, p (t x), p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h23, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h03.trans h23.symm | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, p x, t x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h02, h13⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h02 | (dsimp; rw [h01]; exact h13))))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, x, p x, p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h01, h02, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h01 | exact h02 | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, p x, p x, p x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h12, h23, h02⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h02.trans h12.symm | exact h02 | exact h02.trans h23)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, p (t x), p (t x), p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h12, h23, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h03.trans (h23.symm.trans h12.symm) | exact h03.trans h23.symm | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, p x, p x, t (p x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h12, h02, h13⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h02.trans h12.symm | exact h02 | (dsimp; rw [h12, ← h02] at h13; exact h13))))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, p x, p x, p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h12, h02, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact h02.trans h12.symm | exact h02 | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, t⁻¹ (p (t x)), t⁻¹ (p (t x)), p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h12, h13, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | (dsimp; rw [h03, ← h13]; exact t.symm_apply_apply _) | (dsimp; rw [h03, ← h13, t.symm_apply_apply _]; exact h12) | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, t⁻¹ (p x), p x, p x], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h23, h02, h13⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | (dsimp; rw [h02, h23, ← h13]; exact t.symm_apply_apply _) | exact h02 | exact h02.trans h23)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, t⁻¹ (p (t x)), p (t x), p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h23, h13, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | (dsimp; rw [h03, ← h13]; exact t.symm_apply_apply _) | exact h03.trans h23.symm | exact h03)))
  · exact card_perm_fix3 _ (Equiv.mk (fun x => ⟨![x, t⁻¹ (p (t x)), p x, p (t x)], by simp [permBadEvent]⟩) (fun w => w.1 0) (fun _ => rfl)
      (fun ⟨w, hw⟩ => by simp [permBadEvent] at hw; rcases hw with ⟨h02, h13, h03⟩; exact Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | (dsimp; rw [h03, ← h13]; exact t.symm_apply_apply _) | exact h02 | exact h03)))

/-- Exact formula for the size of each of the 64 intersections in Appendix B.1. -/
private lemma card_permBadInter_eq {q : ℕ} (p t : Equiv.Perm (Fin q))
    (hp : ∀ x, p x ≠ x) (ht : ∀ x, t x ≠ x) (S : Finset (Fin 6)) :
    ((Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ S, w ∈ permBadEvent p t i)).card : ℤ)
      = if S = ∅ then (q : ℤ) ^ 4
        else if S.card = 1 then (q : ℤ) ^ 3
        else if S.card = 2 then (q : ℤ) ^ 2
        else if S = {0, 1, 2, 5} then (fixCount (p * t) : ℤ)
        else if S = {0, 2, 3, 4} then (fixCount (p⁻¹ * t) : ℤ)
        else if S = {1, 3, 4, 5} then (commCount p t : ℤ)
        else if (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
                 ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) then 0
        else (q : ℤ) := by
  have hmem : ∀ (w : Fin 4 → Fin q),
      (∀ i ∈ S, w ∈ permBadEvent p t i) ↔
      ((0 ∈ S → w 0 = w 1) ∧ (1 ∈ S → w 1 = w 2) ∧ (2 ∈ S → w 2 = w 3) ∧
       (3 ∈ S → p (w 0) = w 2) ∧ (4 ∈ S → t (w 1) = w 3) ∧ (5 ∈ S → p (t (w 0)) = w 3)) := by
    intro w
    simp only [permBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i hi
      fin_cases i <;> [exact h0 hi; exact h1 hi; exact h2 hi; exact h3 hi; exact h4 hi; exact h5 hi]
  -- Helper: triangle emptiness
  have htri : (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
               ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) →
      (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ S, w ∈ permBadEvent p t i)).card = 0 := by
    intro hsub
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    have hall := (hmem w).mp (Finset.mem_filter.mp hw).2
    rcases hsub with h | h | h | h
    · have h0 := hall.1 (h (by decide)); have h1 := hall.2.1 (h (by decide)); have h3 := hall.2.2.2.1 (h (by decide))
      exact hp (w 0) (by rw [h3, ← h1, ← h0])
    · have h1 := hall.2.1 (h (by decide)); have h2 := hall.2.2.1 (h (by decide)); have h4 := hall.2.2.2.2.1 (h (by decide))
      exact ht (w 1) (by rw [h4, ← h2, ← h1])
    · have h0 := hall.1 (h (by decide)); have h4 := hall.2.2.2.2.1 (h (by decide)); have h5 := hall.2.2.2.2.2 (h (by decide))
      exact hp (t (w 0)) (by rw [h5, ← h4, ← h0])
    · have h2 := hall.2.2.1 (h (by decide)); have h3 := hall.2.2.2.1 (h (by decide)); have h5 := hall.2.2.2.2.2 (h (by decide))
      exact ht (w 0) (p.injective (by rw [h5, ← h2, ← h3]))
  -- Check the 4 triangles first
  by_cases ht_any : ({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
      ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S
  · have hne0 : S ≠ ∅ := by
      intro he; subst he; rcases ht_any with h | h | h | h
      · exact Finset.notMem_empty 0 (h (by decide))
      · exact Finset.notMem_empty 1 (h (by decide))
      · exact Finset.notMem_empty 0 (h (by decide))
      · exact Finset.notMem_empty 2 (h (by decide))
    have hne1 : S.card ≠ 1 := by
      have : 3 ≤ S.card := by
        rcases ht_any with h | h | h | h
        · exact (by decide : ({0, 1, 3} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({1, 2, 4} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({0, 4, 5} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({2, 3, 5} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
      omega
    have hne2 : S.card ≠ 2 := by
      have : 3 ≤ S.card := by
        rcases ht_any with h | h | h | h
        · exact (by decide : ({0, 1, 3} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({1, 2, 4} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({0, 4, 5} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
        · exact (by decide : ({2, 3, 5} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card h
      omega
    have hnc1 : S ≠ {0, 1, 2, 5} := by
      intro he; subst he; rcases ht_any with h | h | h | h <;> revert h <;> decide
    have hnc2 : S ≠ {0, 2, 3, 4} := by
      intro he; subst he; rcases ht_any with h | h | h | h <;> revert h <;> decide
    have hnc3 : S ≠ {1, 3, 4, 5} := by
      intro he; subst he; rcases ht_any with h | h | h | h <;> revert h <;> decide
    rw [htri ht_any]; simp [hne0, hne1, hne2, hnc1, hnc2, hnc3, ht_any]
  -- Otherwise S is triangle-free; encode S as a 6-bit mask and handle exact cases!
  -- Actually let's use the exact algebraic cases: |S| = 0, 1, 2, 3 (tree), 4 (cycle).
  have hS_le4 : S.card ≤ 4 := by
    by_contra hgt; push Not at hgt
    have : (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
            ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) := by
      have hdec : ∀ T : Finset (Fin 6), 5 ≤ T.card →
          ({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
          ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T := by decide
      exact hdec S hgt
    exact ht_any this
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcard_cases with h0 | h1 | h2 | h3 | h4
  · have he : S = ∅ := Finset.card_eq_zero.mp h0
    subst he; simp [Fintype.card_fun]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.singleton_ne_empty, ↓reduceIte, Finset.card_singleton]
    have hnat : (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ j ∈ ({i} : Finset (Fin 6)), w ∈ permBadEvent p t j)).card = q ^ 3 := by
      fin_cases i
      · exact card_perm_fix1 id _ 0 1 2 3 (by decide) (fun w => by simp [permBadEvent])
      · exact card_perm_fix1 id _ 1 2 0 3 (by decide) (fun w => by simp [permBadEvent])
      · exact card_perm_fix1 id _ 2 3 0 1 (by decide) (fun w => by simp [permBadEvent])
      · exact card_perm_fix1 p _ 0 2 1 3 (by decide) (fun w => by simp [permBadEvent])
      · exact card_perm_fix1 t _ 1 3 0 2 (by decide) (fun w => by simp [permBadEvent])
      · exact card_perm_fix1 (p * t) _ 0 3 1 2 (by decide) (fun w => by simp [permBadEvent, Equiv.Perm.mul_apply])
    exact_mod_cast hnat
  · have hne0 : S ≠ ∅ := by intro h; subst h; simp at h2
    simp only [if_neg hne0, if_neg (by omega : S.card ≠ 1), if_pos h2]
    have hpair_card : ∀ (a b : Fin 6), a < b →
        (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ j ∈ ({a, b} : Finset (Fin 6)), w ∈ permBadEvent p t j)).card = q ^ 2 := by
      intro a b hab
      have hsub : ∀ w, (∀ j ∈ ({a, b} : Finset (Fin 6)), w ∈ permBadEvent p t j) ↔
          w ∈ permBadEvent p t a ∧ w ∈ permBadEvent p t b := fun w => by simp
      simp_rw [hsub]
      fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, x, x, y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, hw⟩ => (w 0, w 3)
            left_inv := fun ⟨x, y⟩ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp only [Finset.mem_filter] at *; simp [permBadEvent] at hw
              ext i; fin_cases i <;> simp [hw.1, hw.2, hw.1.trans hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, x, y, y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 2)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; ext i; fin_cases i <;> simp [hw.1, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, x, p x, y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 3)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1.symm, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, x, y, t x], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 2)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> dsimp
              · exact hw.1
              · rw [hw.1]; exact hw.2 }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, x, y, p (t x)], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 2)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1.symm, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, y, y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1.symm, hw.2.symm, (hw.1.trans hw.2).symm] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, p x, p x, y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 3)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2, hw.2.trans hw.1.symm] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, y, t y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> dsimp
              · exact hw.1
              · exact hw.2 }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, y, p (t x)], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, p x, p x], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2, hw.2.trans hw.1] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, t y, t y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2, hw.2.trans hw.1.symm] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, p (t x), p (t x)], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2, hw.2.trans hw.1.symm] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, p x, t y], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, y, p x, p (t x)], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 1)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw; apply Subtype.ext; funext i; fin_cases i <;> simp [hw.1, hw.2] }
      · exact card_perm_fix2 _
          { toFun := fun ⟨x, y⟩ => ⟨![x, t⁻¹ (p (t x)), y, p (t x)], by simp [permBadEvent]⟩
            invFun := fun ⟨w, _⟩ => (w 0, w 2)
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, hw⟩ => by
              simp [permBadEvent] at hw
              apply Subtype.ext; funext i; fin_cases i <;> simp [hw.2, ← hw.1] }
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact_mod_cast hpair_card a b hlt
    · rw [Finset.pair_comm]; exact_mod_cast hpair_card b a hgt
  · -- `|S| = 3`, triangle-free ⇒ one of the 16 spanning trees, each of size `q`!
    have hne0 : S ≠ ∅ := by intro h; subst h; simp at h3
    have hnc1 : S ≠ {0, 1, 2, 5} := by intro h; subst h; simp at h3
    have hnc2 : S ≠ {0, 2, 3, 4} := by intro h; subst h; simp at h3
    have hnc3 : S ≠ {1, 3, 4, 5} := by intro h; subst h; simp at h3
    simp only [if_neg hne0, if_neg (by omega : S.card ≠ 1), if_neg (by omega : S.card ≠ 2),
      if_neg hnc1, if_neg hnc2, if_neg hnc3, if_neg ht_any]
    exact_mod_cast card_perm_tree p t S h3 ht_any
  · -- `|S| = 4`, triangle-free ⇒ one of the 3 four-cycles!
    have hcyc_aux : ∀ T : Finset (Fin 6), T.card = 4 →
        ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
           ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T) →
        T = {0, 1, 2, 5} ∨ T = {0, 2, 3, 4} ∨ T = {1, 3, 4, 5} := by decide
    have hcyc := hcyc_aux S h4 ht_any
    rcases hcyc with rfl | rfl | rfl
    · simp only [show ({0, 1, 2, 5} : Finset (Fin 6)) ≠ ∅ by decide, ↓reduceIte,
        show ({0, 1, 2, 5} : Finset (Fin 6)).card ≠ 1 by decide,
        show ({0, 1, 2, 5} : Finset (Fin 6)).card ≠ 2 by decide]
      exact_mod_cast (Finset.card_bij (fun x _ => ![x, x, x, x])
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBadEvent] at hx ⊢
          intro i hi; fin_cases i <;> simp_all [Equiv.Perm.mul_apply])
        (fun _ _ _ _ h => by simpa using congrFun h 0)
        (fun w hw => by
          have hall := (hmem w).mp (Finset.mem_filter.mp hw).2
          have h01 := hall.1 (by decide); have h12 := hall.2.1 (by decide)
          have h23 := hall.2.2.1 (by decide); have h03 := hall.2.2.2.2.2 (by decide)
          refine ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change p (t (w 0)) = w 0; rw [h03, ← h23, ← h12, ← h01]
          · ext i; fin_cases i <;> simp [h01, h12.symm, h23.symm, h01.trans h12, (h01.trans h12).trans h23])).symm
    · simp only [show ({0, 2, 3, 4} : Finset (Fin 6)) ≠ ∅ by decide, ↓reduceIte,
        show ({0, 2, 3, 4} : Finset (Fin 6)).card ≠ 1 by decide,
        show ({0, 2, 3, 4} : Finset (Fin 6)).card ≠ 2 by decide,
        show ({0, 2, 3, 4} : Finset (Fin 6)) ≠ {0, 1, 2, 5} by decide]
      exact_mod_cast (Finset.card_bij (fun x _ => ![x, x, p x, p x])
        (fun x hx => by
          have hx' : p⁻¹ (t x) = x := (Finset.mem_filter.mp hx).2
          have htx : t x = p x := by simpa using congrArg (⇑p) hx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBadEvent]
          intro i hi; fin_cases i <;> (try exact absurd hi (by decide)) <;> simp [htx])
        (fun _ _ _ _ h => by simpa using congrFun h 0)
        (fun w hw => by
          have hall := (hmem w).mp (Finset.mem_filter.mp hw).2
          have h01 := hall.1 (by decide); have h23 := hall.2.2.1 (by decide)
          have h02 := hall.2.2.2.1 (by decide); have h13 := hall.2.2.2.2.1 (by decide)
          refine ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change p⁻¹ (t (w 0)) = w 0
            apply p.injective; simpa [Equiv.Perm.mul_apply, h01] using h13.trans (h23.symm.trans h02.symm)
          · exact funext fun i => match i with | 0 => rfl | 1 => h01 | 2 => h02 | 3 => h02.trans h23)).symm
    · simp only [show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ ∅ by decide, ↓reduceIte,
        show ({1, 3, 4, 5} : Finset (Fin 6)).card ≠ 1 by decide,
        show ({1, 3, 4, 5} : Finset (Fin 6)).card ≠ 2 by decide,
        show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ {0, 1, 2, 5} by decide,
        show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ {0, 2, 3, 4} by decide]
      exact_mod_cast (Finset.card_bij (fun x _ => ![x, p x, p x, p (t x)])
        (fun x hx => by
          have hx' : p (t x) = t (p x) := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBadEvent]
          intro i hi; fin_cases i <;> (try exact absurd hi (by decide)) <;> simp [hx'])
        (fun _ _ _ _ h => by simpa using congrFun h 0)
        (fun w hw => by
          have hall := (hmem w).mp (Finset.mem_filter.mp hw).2
          have h12 := hall.2.1 (by decide); have h02 := hall.2.2.2.1 (by decide)
          have h13 := hall.2.2.2.2.1 (by decide); have h03 := hall.2.2.2.2.2 (by decide)
          refine ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [h03, ← h13, h12, ← h02]
          · ext i; fin_cases i <;> simp [h02, h12.trans h02.symm, h03])).symm

/-- **Appendix B.1 (Exact uniform permutation count)**:
For derangements `p, t : Equiv.Perm (Fin q)`, the number of allowed words is
`q^4 - 6q^3 + 15q^2 - 16q + fix(p*t) + fix(p⁻¹*t) + κ(p,t)`. -/
theorem appendixB1_perm_count {q : ℕ} (p t : Equiv.Perm (Fin q))
    (hp : ∀ x, p x ≠ x) (ht : ∀ x, t x ≠ x) :
    ((permAllowedWords q p t).card : ℤ)
      = (q : ℤ) ^ 4 - 6 * (q : ℤ) ^ 3 + 15 * (q : ℤ) ^ 2 - 16 * (q : ℤ)
        + (fixCount (p * t) : ℤ) + (fixCount (p⁻¹ * t) : ℤ) + (commCount p t : ℤ) := by
  have heq : permAllowedWords q p t =
      Finset.univ.filter (fun w => ∀ i : Fin 6, w ∉ permBadEvent p t i) := by
    ext w
    simp only [permAllowedWords, permBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  rw [heq, card_avoid_all_six (permBadEvent p t)]
  simp_rw [card_permBadInter_eq p t hp ht]
  have hc0 : (∑ S : Finset (Fin 6), if S = ∅ then (-1 : ℤ) ^ S.card else 0) = 1 := by decide
  have hc1 : (∑ S : Finset (Fin 6), if S ≠ ∅ ∧ S.card = 1 then (-1 : ℤ) ^ S.card else 0) = -6 := by decide
  have hc2 : (∑ S : Finset (Fin 6), if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card = 2 then (-1 : ℤ) ^ S.card else 0) = 15 := by decide
  have hc3 : (∑ S : Finset (Fin 6),
      if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card ≠ 2 ∧ S ≠ {0, 1, 2, 5} ∧ S ≠ {0, 2, 3, 4} ∧ S ≠ {1, 3, 4, 5} ∧
         ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
            ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S)
      then (-1 : ℤ) ^ S.card else 0) = -16 := by decide
  have hterm : ∀ S : Finset (Fin 6),
      (-1 : ℤ) ^ S.card *
        (if S = ∅ then (q : ℤ) ^ 4
         else if S.card = 1 then (q : ℤ) ^ 3
         else if S.card = 2 then (q : ℤ) ^ 2
         else if S = {0, 1, 2, 5} then (fixCount (p * t) : ℤ)
         else if S = {0, 2, 3, 4} then (fixCount (p⁻¹ * t) : ℤ)
         else if S = {1, 3, 4, 5} then (commCount p t : ℤ)
         else if (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
                  ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) then 0
         else (q : ℤ))
      = (if S = ∅ then (-1 : ℤ) ^ S.card else 0) * (q : ℤ) ^ 4
        + (if S ≠ ∅ ∧ S.card = 1 then (-1 : ℤ) ^ S.card else 0) * (q : ℤ) ^ 3
        + (if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card = 2 then (-1 : ℤ) ^ S.card else 0) * (q : ℤ) ^ 2
        + (if S = {0, 1, 2, 5} then (fixCount (p * t) : ℤ) else 0)
        + (if S = {0, 2, 3, 4} then (fixCount (p⁻¹ * t) : ℤ) else 0)
        + (if S = {1, 3, 4, 5} then (commCount p t : ℤ) else 0)
        + (if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card ≠ 2 ∧ S ≠ {0, 1, 2, 5} ∧ S ≠ {0, 2, 3, 4} ∧ S ≠ {1, 3, 4, 5} ∧
              ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
                 ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S)
           then (-1 : ℤ) ^ S.card else 0) * (q : ℤ) := by
    intro S
    by_cases h0 : S = ∅
    · subst h0
      simp only [Finset.card_empty, pow_zero, one_mul, ↓reduceIte,
        ne_eq, not_true_eq_false, false_and, zero_mul, add_zero,
        show (∅ : Finset (Fin 6)) ≠ {0, 1, 2, 5} by decide,
        show (∅ : Finset (Fin 6)) ≠ {0, 2, 3, 4} by decide,
        show (∅ : Finset (Fin 6)) ≠ {1, 3, 4, 5} by decide]
    · by_cases h1 : S.card = 1
      · have hnc1 : S ≠ {0, 1, 2, 5} := by intro h; subst h; simp at h1
        have hnc2 : S ≠ {0, 2, 3, 4} := by intro h; subst h; simp at h1
        have hnc3 : S ≠ {1, 3, 4, 5} := by intro h; subst h; simp at h1
        simp [h0, h1, hnc1, hnc2, hnc3]
      · by_cases h2 : S.card = 2
        · have hnc1 : S ≠ {0, 1, 2, 5} := by intro h; subst h; simp at h2
          have hnc2 : S ≠ {0, 2, 3, 4} := by intro h; subst h; simp at h2
          have hnc3 : S ≠ {1, 3, 4, 5} := by intro h; subst h; simp at h2
          simp [h0, h1, h2, hnc1, hnc2, hnc3]
        · by_cases h4a : S = {0, 1, 2, 5}
          · subst h4a
            simp only [show ({0, 1, 2, 5} : Finset (Fin 6)) ≠ ∅ by decide,
              show ({0, 1, 2, 5} : Finset (Fin 6)).card = 4 by decide,
              show ({0, 1, 2, 5} : Finset (Fin 6)) ≠ {0, 2, 3, 4} by decide,
              show ({0, 1, 2, 5} : Finset (Fin 6)) ≠ {1, 3, 4, 5} by decide,
              ↓reduceIte]; norm_num
          · by_cases h4b : S = {0, 2, 3, 4}
            · subst h4b
              simp only [show ({0, 2, 3, 4} : Finset (Fin 6)) ≠ ∅ by decide,
                show ({0, 2, 3, 4} : Finset (Fin 6)).card = 4 by decide,
                show ({0, 2, 3, 4} : Finset (Fin 6)) ≠ {0, 1, 2, 5} by decide,
                show ({0, 2, 3, 4} : Finset (Fin 6)) ≠ {1, 3, 4, 5} by decide,
                ↓reduceIte]; norm_num
            · by_cases h4c : S = {1, 3, 4, 5}
              · subst h4c
                simp only [show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ ∅ by decide,
                  show ({1, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide,
                  show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ {0, 1, 2, 5} by decide,
                  show ({1, 3, 4, 5} : Finset (Fin 6)) ≠ {0, 2, 3, 4} by decide,
                  ↓reduceIte]; norm_num
              · by_cases htr : ({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
                    ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S
                · simp [h0, h1, h2, h4a, h4b, h4c, htr]
                · simp [h0, h1, h2, h4a, h4b, h4c, htr]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_empty, pow_zero]
  rw [hc1, hc2, hc3]; ring

private lemma fixCount_le {q : ℕ} (σ : Equiv.Perm (Fin q)) : fixCount σ ≤ q :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma fixCount_eq_self_iff {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    fixCount σ = q ↔ σ = 1 := by
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun x : Fin q => σ x = x) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [fixCount] using h)
    ext x
    have hm : x ∈ Finset.univ.filter (fun x : Fin q => σ x = x) := by rw [hsub]; simp
    exact congrArg Fin.val (Finset.mem_filter.mp hm).2
  · rintro rfl; simp [fixCount]

private lemma commCount_le {q : ℕ} (p t : Equiv.Perm (Fin q)) : commCount p t ≤ q :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- **Appendix B.1 (Even maximum)**:
For derangements `p, t`, `fix(p*t) + fix(p⁻¹*t) + κ(p,t) ≤ 3q`, with equality iff
`p = t` is an involution. For even `q ≥ 2`, equality is attained. -/
theorem appendixB1_even_max {q : ℕ} :
    (∀ (p t : Equiv.Perm (Fin q)), (∀ x, p x ≠ x) → (∀ x, t x ≠ x) →
      fixCount (p * t) + fixCount (p⁻¹ * t) + commCount p t ≤ 3 * q ∧
      (fixCount (p * t) + fixCount (p⁻¹ * t) + commCount p t = 3 * q ↔ p = t ∧ p * p = 1)) ∧
    (Even q → 2 ≤ q → ∃ p : Equiv.Perm (Fin q),
      (∀ x, p x ≠ x) ∧ p * p = 1 ∧
      fixCount (p * p) + fixCount (p⁻¹ * p) + commCount p p = 3 * q) := by
  refine ⟨fun p t _ _ => ?_, fun heven hq2 => ?_⟩
  · have h1 := fixCount_le (p * t)
    have h2 := fixCount_le (p⁻¹ * t)
    have h3 := commCount_le p t
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq
      have hf1 : fixCount (p * t) = q := by omega
      have hf2 : fixCount (p⁻¹ * t) = q := by omega
      have hpt : p * t = 1 := (fixCount_eq_self_iff _).mp hf1
      have hinv : p⁻¹ * t = 1 := (fixCount_eq_self_iff _).mp hf2
      have hpeq : p = t := by
        have := congrArg (p * ·) hinv; simpa [← mul_assoc] using this.symm
      exact ⟨hpeq, hpeq ▸ hpt⟩
    · rintro ⟨rfl, hinv⟩
      have hf1 : fixCount (p * p) = q := (fixCount_eq_self_iff _).mpr hinv
      have hf2 : fixCount (p⁻¹ * p) = q := (fixCount_eq_self_iff _).mpr (by simp)
      have hc : commCount p p = q := by simp [commCount]
      omega
  · -- Even `q`: pair `2m ↔ 2m + 1`.
    let f : Fin q → Fin q := fun x =>
      if h : x.val % 2 = 0 then ⟨x.val + 1, by obtain ⟨r, hr⟩ := heven; omega⟩
      else ⟨x.val - 1, by omega⟩
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      ext; dsimp [f]
      by_cases h : x.val % 2 = 0
      · simp [h, show (x.val + 1) % 2 ≠ 0 by omega]
      · simp [h, show (x.val - 1) % 2 = 0 by omega]; omega
    let p : Equiv.Perm (Fin q) := ⟨f, f, hf_inv, hf_inv⟩
    have hp_inv : p * p = 1 := by ext x; exact congrArg Fin.val (hf_inv x)
    have hp_der : ∀ x, p x ≠ x := fun x h => by
      have hv := congrArg Fin.val h; dsimp [p, f] at hv
      by_cases hm : x.val % 2 = 0 <;> simp [hm] at hv <;> omega
    refine ⟨p, hp_der, hp_inv, ?_⟩
    have hf1 : fixCount (p * p) = q := (fixCount_eq_self_iff _).mpr hp_inv
    have hf2 : fixCount (p⁻¹ * p) = q := (fixCount_eq_self_iff _).mpr (by simp)
    have hc : commCount p p = q := by simp [commCount]
    omega

/-- **Appendix B.1 (Odd maximum)**:
For odd `q ≥ 3` and derangements `p, t`, `fix(p*t) + fix(p⁻¹*t) + κ(p,t) ≤ 3q - 3`,
and this bound is attained. -/
theorem appendixB1_odd_max {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q) :
    (∀ (p t : Equiv.Perm (Fin q)), (∀ x, p x ≠ x) → (∀ x, t x ≠ x) →
      fixCount (p * t) + fixCount (p⁻¹ * t) + commCount p t ≤ 3 * q - 3) ∧
    (∃ (p t : Equiv.Perm (Fin q)), (∀ x, p x ≠ x) ∧ (∀ x, t x ≠ x) ∧
      fixCount (p * t) + fixCount (p⁻¹ * t) + commCount p t = 3 * q - 3) := by
  have hfix_ne_sub1 : ∀ (σ : Equiv.Perm (Fin q)), fixCount σ ≠ q - 1 := by
    intro σ h
    have hcomp : (Finset.univ.filter fun x : Fin q => σ x ≠ x).card = 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : Fin q => σ x = x)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      change fixCount σ + (Finset.univ.filter fun x : Fin q => σ x ≠ x).card = q at h1
      rw [h] at h1; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
    have hxm : σ x ≠ x := (Finset.mem_filter.mp (hx.symm ▸ Finset.mem_singleton_self x : x ∈ Finset.univ.filter (fun y : Fin q => σ y ≠ y))).2
    have hfx : σ (σ x) ≠ σ x := fun heq => hxm (σ.injective heq)
    have hm : σ x ∈ Finset.univ.filter (fun y : Fin q => σ y ≠ y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
    rw [hx, Finset.mem_singleton] at hm
    exact hxm hm
  have hsq_le : ∀ (σ : Equiv.Perm (Fin q)), (∀ x, σ x ≠ x) → fixCount (σ * σ) ≤ q - 3 := by
    intro σ hder
    have hodd_nonfix : ∀ (τ : Equiv.Perm (Fin q)), (∀ x, τ x ≠ x) → τ * τ = 1 → False := by
      intro τ hdt hinv
      -- Every orbit has size 2, contradicting odd `q`.
      have h2 : Even (Finset.univ : Finset (Fin q)).card := by
        let S := (Finset.univ : Finset (Fin q)).filter (fun x => x < τ x)
        have hpart : (Finset.univ : Finset (Fin q)) = S ∪ S.image τ := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, S,
            Finset.mem_filter, true_and, true_iff]
          rcases lt_or_gt_of_ne (hdt x).symm with hlt | hgt
          · exact Or.inl hlt
          · refine Or.inr ⟨τ x, ?_, ?_⟩
            · have : τ (τ x) = x := congrArg (fun f : Equiv.Perm (Fin q) => f x) hinv
              simpa [this] using hgt
            · exact congrArg (fun f : Equiv.Perm (Fin q) => f x) hinv
        have hdisj : Disjoint S (S.image τ) := Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
          have hx := (Finset.mem_filter.mp h1).2
          have hy' := (Finset.mem_filter.mp hy).2
          have : τ (τ y) = y := congrArg (fun f : Equiv.Perm (Fin q) => f y) hinv
          rw [this] at hx; exact lt_asymm hx hy'
        rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ τ.injective]
        exact ⟨S.card, rfl⟩
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact (Nat.not_even_iff_odd.mpr hodd) h2
    have hnot_all : fixCount (σ * σ) ≠ q := fun heq =>
      hodd_nonfix σ hder ((fixCount_eq_self_iff _).mp heq)
    have hnot_sub1 : fixCount (σ * σ) ≠ q - 1 := hfix_ne_sub1 _
    have hnot_sub2 : fixCount (σ * σ) ≠ q - 2 := by
      intro h2
      have hcomp : (Finset.univ.filter fun x : Fin q => (σ * σ) x ≠ x).card = 2 := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : Fin q => (σ * σ) x = x)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        change fixCount (σ * σ) + (Finset.univ.filter fun x : Fin q => (σ * σ) x ≠ x).card = q at h1
        rw [h2] at h1; omega
      -- On the complement of fixed points of σ^2 (which has size 2), σ restricts to a derangement involution,
      -- and on the fixed points of σ^2 (which has odd size q - 2), σ is ALSO a derangement involution!
      let F : Finset (Fin q) := Finset.univ.filter (fun x => (σ * σ) x = x)
      have hF_card : F.card = q - 2 := h2
      have hF_inv : ∀ x ∈ F, σ x ∈ F := fun x hx => by
        have hfx : σ (σ x) = x := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change σ (σ (σ x)) = σ x; rw [hfx]⟩
      let S := F.filter (fun x => x < σ x)
      have hpart : F = S ∪ S.image σ := by
        ext x; simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter]
        constructor
        · intro hx
          have hfx : σ (σ x) = x := (Finset.mem_filter.mp hx).2
          rcases lt_or_gt_of_ne (hder x).symm with hlt | hgt
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨σ x, ⟨hF_inv x hx, by rwa [hfx]⟩, hfx⟩
        · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
          · exact hx
          · exact hF_inv y hy
      have hdisj : Disjoint S (S.image σ) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
        have hx := (Finset.mem_filter.mp h1).2
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        have hfy : σ (σ y) = y := (Finset.mem_filter.mp hy1).2
        rw [hfy] at hx; exact lt_asymm hx hy2
      have hev : Even F.card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective]
        exact ⟨S.card, rfl⟩
      rw [hF_card] at hev
      obtain ⟨m, hm⟩ := hodd; obtain ⟨r, hr⟩ := hev; omega
    have hle := fixCount_le (σ * σ)
    omega
  constructor
  · intro p t hp ht
    have h1 := fixCount_le (p * t)
    have h2 := fixCount_le (p⁻¹ * t)
    have h3 := commCount_le p t
    by_cases hf1 : fixCount (p * t) = q
    · have ht_eq : t = p⁻¹ := by
        have := congrArg (p⁻¹ * ·) ((fixCount_eq_self_iff _).mp hf1)
        simpa [← mul_assoc] using this
      have h2' : fixCount (p⁻¹ * p⁻¹) ≤ q - 3 := hsq_le p⁻¹ (fun x h => hp x (by
        have := congrArg (⇑p) h; exact (by simpa using this : x = p x).symm))
      have hf2' : fixCount (p⁻¹ * t) = fixCount (p⁻¹ * p⁻¹) := by rw [ht_eq]
      omega
    · by_cases hf2 : fixCount (p⁻¹ * t) = q
      · have ht_eq : t = p := by
          have := congrArg (p * ·) ((fixCount_eq_self_iff _).mp hf2)
          simpa [← mul_assoc] using this
        have hf1' : fixCount (p * t) = fixCount (p * p) := by rw [ht_eq]
        have := hsq_le p hp
        omega
      · have hne1 := hfix_ne_sub1 (p * t)
        have hne2 := hfix_ne_sub1 (p⁻¹ * t)
        omega
  · -- Construct `p = t` as a 3-cycle on `0, 1, 2` and disjoint transpositions on `3..q-1`.
    let f : Fin q → Fin q := fun x =>
      if x.val = 0 then ⟨1, by omega⟩
      else if x.val = 1 then ⟨2, by omega⟩
      else if x.val = 2 then ⟨0, by omega⟩
      else if h : x.val % 2 = 1 then ⟨x.val + 1, by obtain ⟨r, hr⟩ := hodd; omega⟩
      else ⟨x.val - 1, by omega⟩
    let g : Fin q → Fin q := fun x =>
      if x.val = 0 then ⟨2, by omega⟩
      else if x.val = 1 then ⟨0, by omega⟩
      else if x.val = 2 then ⟨1, by omega⟩
      else if h : x.val % 2 = 1 then ⟨x.val + 1, by obtain ⟨r, hr⟩ := hodd; omega⟩
      else ⟨x.val - 1, by omega⟩
    have hfg : ∀ x, g (f x) = x := fun x => by
      ext; dsimp [f, g]
      by_cases h0 : x.val = 0; · simp [h0]
      by_cases h1 : x.val = 1; · simp [h0, h1]
      by_cases h2 : x.val = 2; · simp [h0, h1, h2]
      by_cases hm : x.val % 2 = 1
      · simp [h0, h1, h2, hm, show x.val + 1 ≠ 0 by omega, show x.val + 1 ≠ 1 by omega,
          show x.val + 1 ≠ 2 by omega, show (x.val + 1) % 2 ≠ 1 by omega]
      · simp [h0, h1, h2, hm, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≠ 1 by omega,
          show x.val - 1 ≠ 2 by omega, show (x.val - 1) % 2 = 1 by omega]; omega
    have hgf : ∀ x, f (g x) = x := fun x => by
      ext; dsimp [f, g]
      by_cases h0 : x.val = 0; · simp [h0]
      by_cases h1 : x.val = 1; · simp [h0, h1]
      by_cases h2 : x.val = 2; · simp [h0, h1, h2]
      by_cases hm : x.val % 2 = 1
      · simp [h0, h1, h2, hm, show x.val + 1 ≠ 0 by omega, show x.val + 1 ≠ 1 by omega,
          show x.val + 1 ≠ 2 by omega, show (x.val + 1) % 2 ≠ 1 by omega]
      · simp [h0, h1, h2, hm, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≠ 1 by omega,
          show x.val - 1 ≠ 2 by omega, show (x.val - 1) % 2 = 1 by omega]; omega
    let p : Equiv.Perm (Fin q) := ⟨f, g, hfg, hgf⟩
    have hp_der : ∀ x, p x ≠ x := fun x h => by
      have hv := congrArg Fin.val h; dsimp [p, f] at hv
      by_cases h0 : x.val = 0; · simp [h0] at hv
      by_cases h1 : x.val = 1; · simp [h0, h1] at hv
      by_cases h2 : x.val = 2; · simp [h0, h1, h2] at hv
      by_cases hm : x.val % 2 = 1 <;> simp [h0, h1, h2, hm] at hv <;> omega
    have hfix_pp : fixCount (p * p) = q - 3 := by
      have hset : Finset.univ.filter (fun x : Fin q => (p * p) x = x) =
          Finset.univ.filter (fun x : Fin q => 3 ≤ x.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, Fin.ext_iff]
        dsimp [p, f]
        by_cases h0 : x.val = 0; · simp [h0]
        by_cases h1 : x.val = 1; · simp [h0, h1]
        by_cases h2 : x.val = 2; · simp [h0, h1, h2]
        have h3 : 3 ≤ x.val := by omega
        by_cases hm : x.val % 2 = 1
        · simp [h0, h1, h2, h3, hm, show x.val + 1 ≠ 0 by omega, show x.val + 1 ≠ 1 by omega,
            show x.val + 1 ≠ 2 by omega, show (x.val + 1) % 2 ≠ 1 by omega]
        · simp [h0, h1, h2, h3, hm, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≠ 1 by omega,
            show x.val - 1 ≠ 2 by omega, show (x.val - 1) % 2 = 1 by omega]; omega
      rw [fixCount, hset]
      have hsd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : Fin q => 3 ≤ x.val)
      have hlt3 : (Finset.univ.filter (fun x : Fin q => ¬ 3 ≤ x.val)).card = 3 := by
        have heq : Finset.univ.filter (fun x : Fin q => ¬ 3 ≤ x.val) =
            ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin q)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [heq]; simp [Finset.card_insert_of_notMem, Fin.ext_iff]
      simp only [Finset.card_univ, Fintype.card_fin] at hsd; omega
    refine ⟨p, p, hp_der, hp_der, ?_⟩
    have hf2 : fixCount (p⁻¹ * p) = q := (fixCount_eq_self_iff _).mpr (by simp)
    have hc : commCount p p = q := by simp [commCount]
    omega

/-! ### Section B.2: Cyclic and ordinary shifts -/

/-- **Appendix B.2 (Cyclic shift count)**:
For `q ≥ 3` and `p = t = finRotate q` (shift `+1 mod q`), the allowed word count is
`q^4 - 6q^3 + 15q^2 - 14q`. -/
theorem appendixB2_cyclic_shift {q : ℕ} (hq : 3 ≤ q) :
    let p : Equiv.Perm (Fin q) :=
      { toFun := fun x => ⟨(x.val + 1) % q, Nat.mod_lt _ (by omega)⟩
        invFun := fun x => ⟨(x.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
        left_inv := fun x => by
          ext; dsimp
          have hx := x.isLt
          by_cases h1 : x.val + 1 < q
          · rw [Nat.mod_eq_of_lt h1, show x.val + 1 + q - 1 = x.val + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · have hxq : x.val + 1 = q := by omega
            rw [hxq, Nat.mod_self, show 0 + q - 1 = q - 1 by omega,
              Nat.mod_eq_of_lt (by omega : q - 1 < q)]; omega
        right_inv := fun x => by
          ext; dsimp
          have hx := x.isLt
          by_cases h0 : x.val = 0
          · rw [h0, show 0 + q - 1 = q - 1 by omega, Nat.mod_eq_of_lt (by omega : q - 1 < q),
              Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_self]
          · rw [show x.val + q - 1 = (x.val - 1) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x.val - 1 < q),
              Nat.sub_add_cancel (by omega : 1 ≤ x.val), Nat.mod_eq_of_lt hx] }
    ((permAllowedWords q p p).card : ℤ)
      = (q : ℤ) ^ 4 - 6 * (q : ℤ) ^ 3 + 15 * (q : ℤ) ^ 2 - 14 * (q : ℤ) := by
  intro p
  have hp : ∀ x, p x ≠ x := fun x h => by
    have hv := congrArg Fin.val h; dsimp [p] at hv
    have hx := x.isLt
    by_cases h1 : x.val + 1 < q
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show x.val + 1 = q by omega, Nat.mod_self] at hv; omega
  have hpp : fixCount (p * p) = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
    have hv := congrArg Fin.val (Finset.mem_filter.mp hx).2
    dsimp [p, Equiv.Perm.mul_apply] at hv
    have hlt := x.isLt
    by_cases h2 : x.val + 2 < q
    · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < q), Nat.mod_eq_of_lt h2] at hv; omega
    · by_cases h1 : x.val + 1 < q
      · rw [Nat.mod_eq_of_lt h1, show x.val + 1 + 1 = q by omega, Nat.mod_self] at hv; omega
      · rw [show x.val + 1 = q by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < q)] at hv; omega
  have hf2 : fixCount (p⁻¹ * p) = q := (fixCount_eq_self_iff _).mpr (by simp)
  have hc : commCount p p = q := by simp [commCount]
  rw [appendixB1_perm_count p p hp hp, hpp, hf2, hc]
  push_cast; ring

/-- Allowed 4-tuples `(a, b, c, d) ∈ (Fin q)^4` for the ordinary integer shift constraints:
`a ≠ b, b ≠ c, c ≠ d, a + 1 ≠ c, b + 1 ≠ d, a + 2 ≠ d`. -/
def ordinaryShiftWords (q : ℕ) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter fun w =>
    (w 0).val ≠ (w 1).val ∧ (w 1).val ≠ (w 2).val ∧ (w 2).val ≠ (w 3).val ∧
    (w 0).val + 1 ≠ (w 2).val ∧ (w 1).val + 1 ≠ (w 3).val ∧ (w 0).val + 2 ≠ (w 3).val

private def ordBadEvent (q : ℕ) (i : Fin 6) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter fun w =>
    if i = 0 then (w 0).val = (w 1).val
    else if i = 1 then (w 1).val = (w 2).val
    else if i = 2 then (w 2).val = (w 3).val
    else if i = 3 then (w 0).val + 1 = (w 2).val
    else if i = 4 then (w 1).val + 1 = (w 3).val
    else (w 0).val + 2 = (w 3).val

private lemma card_lin_shift1 {q : ℕ} (hq : 2 ≤ q) (s : ℕ) (hs : s ≤ 2) :
    (Finset.univ.filter fun p : Fin q × Fin q => p.1.val + s = p.2.val).card = q - s := by
  refine (Finset.card_bij (fun (a : Fin (q - s)) _ =>
      (⟨a.val, by omega⟩, ⟨a.val + s, by omega⟩)) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro a _; simp
  · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun p : Fin q × Fin q => p.1.val) h)
  · intro ⟨a, b⟩ h
    have hv := (Finset.mem_filter.mp h).2; dsimp only at hv
    have hb := b.isLt
    exact ⟨⟨a.val, by omega⟩, Finset.mem_univ _, by ext <;> dsimp <;> omega⟩

private lemma card_ord_span {q : ℕ} (hq : 2 ≤ q) (c0 c1 c2 c3 : ℤ) (s : ℕ) (hs : s ≤ 2)
    (hmin : min (min c0 c1) (min c2 c3) = 0)
    (hmax : max (max c0 c1) (max c2 c3) = s) :
    ((Finset.univ.filter fun w : Fin 4 → Fin q =>
        ((w 1).val : ℤ) - (w 0).val = c1 - c0 ∧
        ((w 2).val : ℤ) - (w 0).val = c2 - c0 ∧
        ((w 3).val : ℤ) - (w 0).val = c3 - c0).card : ℤ) = (q : ℤ) - s := by
  have hcb : ∀ x ∈ ({c0, c1, c2, c3} : Finset ℤ), 0 ≤ x ∧ x ≤ s := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hc0_b := hcb c0 (by simp)
  have hc1_b := hcb c1 (by simp)
  have hc2_b := hcb c2 (by simp)
  have hc3_b := hcb c3 (by simp)
  have hnat : (Finset.univ.filter fun w : Fin 4 → Fin q =>
        ((w 1).val : ℤ) - (w 0).val = c1 - c0 ∧
        ((w 2).val : ℤ) - (w 0).val = c2 - c0 ∧
        ((w 3).val : ℤ) - (w 0).val = c3 - c0).card = q - s := by
    refine (Finset.card_bij (fun (t : Fin (q - s)) _ =>
        fun i : Fin 4 =>
          match i with
          | 0 => ⟨(t.val + c0).toNat, by omega⟩
          | 1 => ⟨(t.val + c1).toNat, by omega⟩
          | 2 => ⟨(t.val + c2).toNat, by omega⟩
          | 3 => ⟨(t.val + c3).toNat, by omega⟩) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨by omega, by omega, by omega⟩
    · intro t1 _ t2 _ hEq
      have hv := congrArg Fin.val (congrFun hEq 0); dsimp at hv; exact Fin.ext (by omega)
    · intro w hw
      have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hw).2
      let tv : ℤ := (w 0).val - c0
      have htv0 : 0 ≤ tv := by
        have h1' : 0 ≤ tv + c1 := by omega
        have h2' : 0 ≤ tv + c2 := by omega
        have h3' : 0 ≤ tv + c3 := by omega
        omega
      have htv_lt : tv < q - s := by
        have h1' : tv + c1 < q := by omega
        have h2' : tv + c2 < q := by omega
        have h3' : tv + c3 < q := by omega
        omega
      refine ⟨⟨tv.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i; fin_cases i <;> (ext; dsimp; omega)
  have hsq : s ≤ q := by omega
  rw [hnat, Nat.cast_sub hsq]

private def ordC4 (S : Finset (Fin 6)) : ℤ := if S = ∅ then 1 else 0
private def ordC3 (S : Finset (Fin 6)) : ℤ :=
  if S ∈ ({ {0}, {1}, {2}, {3}, {4}, {5} } : Finset (Finset (Fin 6))) then 1 else 0
private def ordC2 (S : Finset (Fin 6)) : ℤ :=
  if S ∈ ({ {3}, {4} } : Finset (Finset (Fin 6))) then -1
  else if S = {5} then -2
  else if S ∈ ({ {0, 1}, {1, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}, {0, 4}, {2, 3},
                 {0, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 2}, {3, 4}, {1, 5} } : Finset (Finset (Fin 6))) then 1
  else 0
private def ordC1 (S : Finset (Fin 6)) : ℤ :=
  if S ∈ ({ {0, 3}, {1, 3}, {1, 4}, {2, 4}, {0, 4}, {2, 3} } : Finset (Finset (Fin 6))) then -1
  else if S ∈ ({ {0, 5}, {2, 5}, {3, 5}, {4, 5}, {3, 4}, {1, 5} } : Finset (Finset (Fin 6))) then -2
  else if S ∈ ({ {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 5},
                 {0, 1, 5}, {0, 2, 5}, {0, 3, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
                 {2, 3, 4}, {2, 4, 5}, {3, 4, 5}, {0, 2, 3, 4}, {1, 3, 4, 5} } : Finset (Finset (Fin 6))) then 1
  else 0
private def ordC0 (S : Finset (Fin 6)) : ℤ :=
  if S = {3, 4} then 1
  else if S ∈ ({ {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4}, {0, 2, 3, 4} } : Finset (Finset (Fin 6))) then -1
  else if S ∈ ({ {0, 1, 5}, {0, 2, 5}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
                 {2, 4, 5}, {3, 4, 5}, {1, 3, 4, 5} } : Finset (Finset (Fin 6))) then -2
  else 0

private def ordSpanVal (q : ℕ) (S : Finset (Fin 6)) : ℤ :=
  ordC4 S * (q : ℤ) ^ 4 + ordC3 S * (q : ℤ) ^ 3 + ordC2 S * (q : ℤ) ^ 2 + ordC1 S * (q : ℤ) + ordC0 S

private def mask6 (m : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => m.val.testBit i.val = true)

set_option maxHeartbeats 800000 in
private lemma ord_rem_cases (S : Finset (Fin 6)) (h0 : S ≠ ∅)
    (htr : ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
              ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S ∨
              ({0, 1, 2, 5} : Finset (Fin 6)) ⊆ S)) :
    S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {4} ∨ S = {5} ∨
    S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 3} ∨ S = {1, 3} ∨ S = {1, 4} ∨ S = {2, 4} ∨
    S = {0, 4} ∨ S = {2, 3} ∨ S = {0, 5} ∨ S = {2, 5} ∨ S = {3, 5} ∨ S = {4, 5} ∨
    S = {0, 2} ∨ S = {3, 4} ∨ S = {1, 5} ∨
    S = {0, 1, 2} ∨ S = {0, 1, 4} ∨ S = {0, 2, 3} ∨ S = {0, 2, 4} ∨ S = {0, 3, 4} ∨
    S = {1, 2, 3} ∨ S = {1, 2, 5} ∨ S = {0, 1, 5} ∨ S = {0, 2, 5} ∨ S = {0, 3, 5} ∨
    S = {1, 3, 4} ∨ S = {1, 3, 5} ∨ S = {1, 4, 5} ∨ S = {2, 3, 4} ∨ S = {2, 4, 5} ∨
    S = {3, 4, 5} ∨ S = {0, 2, 3, 4} ∨ S = {1, 3, 4, 5} := by
  have h1 : ∀ T : Finset (Fin 6), T.card = 1 →
      T = {0} ∨ T = {1} ∨ T = {2} ∨ T = {3} ∨ T = {4} ∨ T = {5} := fun T hc => by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases a <;> tauto
  have h2 : ∀ T : Finset (Fin 6), T.card = 2 →
      T = {0, 1} ∨ T = {1, 2} ∨ T = {0, 3} ∨ T = {1, 3} ∨ T = {1, 4} ∨ T = {2, 4} ∨
      T = {0, 4} ∨ T = {2, 3} ∨ T = {0, 5} ∨ T = {2, 5} ∨ T = {3, 5} ∨ T = {4, 5} ∨
      T = {0, 2} ∨ T = {3, 4} ∨ T = {1, 5} := fun T hc => by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | tauto | (rw [Finset.pair_comm]; tauto)
  have h3_bit : ∀ m : Fin 64,
      let b0 := m.val.testBit 0; let b1 := m.val.testBit 1; let b2 := m.val.testBit 2
      let b3 := m.val.testBit 3; let b4 := m.val.testBit 4; let b5 := m.val.testBit 5
      (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat = 3) →
      !((b0 && b1 && b3) || (b1 && b2 && b4) || (b0 && b4 && b5) || (b2 && b3 && b5)) = true →
      m.val ∈ ([7, 19, 35, 13, 21, 37, 25, 41, 14, 38, 26, 42, 50, 28, 52, 56] : List Nat) := by decide
  have h4 : ∀ T : Finset (Fin 6), T.card = 4 →
      ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
         ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T) →
      T = {0, 1, 2, 5} ∨ T = {0, 2, 3, 4} ∨ T = {1, 3, 4, 5} := by decide
  have h5 : ∀ T : Finset (Fin 6), 5 ≤ T.card →
      ({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
      ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T := by decide
  have htr4 : ¬ (({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
      ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S) := by tauto
  have hle4 : S.card ≤ 4 := by
    by_contra hgt; rcases h5 S (by omega) with h | h | h | h <;> exact htr (by tauto)
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with c1 | c2 | c3 | c4
  · have := h1 S c1; tauto
  · rcases h2 S c2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  · let mv : Nat := (if (0 : Fin 6) ∈ S then 1 else 0) + (if (1 : Fin 6) ∈ S then 2 else 0) +
      (if (2 : Fin 6) ∈ S then 4 else 0) + (if (3 : Fin 6) ∈ S then 8 else 0) +
      (if (4 : Fin 6) ∈ S then 16 else 0) + (if (5 : Fin 6) ∈ S then 32 else 0)
    have hmlt : mv < 64 := by dsimp [mv]; split_ifs <;> omega
    have hbit0 : ∀ (b : Bool) (n : Nat), (b.toNat + 2 * n).testBit 0 = b := by
      intro b n; cases b <;> simp [Nat.testBit_zero, Nat.mul_add_mod]
    have hbitS : ∀ (b : Bool) (n k : Nat), (b.toNat + 2 * n).testBit (k + 1) = n.testBit k := by
      intro b n k; cases b <;> simp [Nat.testBit_succ, Nat.add_mul_div_left]
    have htb_aux : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
        (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat).testBit i.val
          = ![b0, b1, b2, b3, b4, b5] i := by
      intro b0 b1 b2 b3 b4 b5 i
      have heq : b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat
          = b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * (b4.toNat + 2 * b5.toNat)))) := by ring
      rw [heq]; fin_cases i <;> simp [hbit0, hbitS, Nat.testBit_zero]
      cases b5 <;> decide
    have hdec : ∀ (P : Prop) [Decidable P], (decide P).toNat = if P then 1 else 0 :=
      fun P _ => by by_cases h : P <;> simp [h]
    have htb : ∀ i : Fin 6, mv.testBit i.val = decide (i ∈ S) := fun i => by
      have hm_eq : mv = (decide ((0 : Fin 6) ∈ S)).toNat + 2 * (decide ((1 : Fin 6) ∈ S)).toNat +
          4 * (decide ((2 : Fin 6) ∈ S)).toNat + 8 * (decide ((3 : Fin 6) ∈ S)).toNat +
          16 * (decide ((4 : Fin 6) ∈ S)).toNat + 32 * (decide ((5 : Fin 6) ∈ S)).toNat := by
        dsimp [mv]; simp only [hdec]; split_ifs <;> omega
      rw [hm_eq, htb_aux]
      fin_cases i <;> rfl
    have hcard_b : (mv.testBit 0).toNat + (mv.testBit 1).toNat + (mv.testBit 2).toNat +
        (mv.testBit 3).toNat + (mv.testBit 4).toNat + (mv.testBit 5).toNat = 3 := by
      have : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [this, Fin.sum_univ_six] at c3
      rw [htb ⟨0, by omega⟩, htb ⟨1, by omega⟩, htb ⟨2, by omega⟩,
          htb ⟨3, by omega⟩, htb ⟨4, by omega⟩, htb ⟨5, by omega⟩]
      simpa only [hdec, show (⟨0, by omega⟩ : Fin 6) = 0 from rfl,
        show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨2, by omega⟩ : Fin 6) = 2 from rfl,
        show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨4, by omega⟩ : Fin 6) = 4 from rfl,
        show (⟨5, by omega⟩ : Fin 6) = 5 from rfl] using c3
    have hnt : !((mv.testBit 0 && mv.testBit 1 && mv.testBit 3) ||
                 (mv.testBit 1 && mv.testBit 2 && mv.testBit 4) ||
                 (mv.testBit 0 && mv.testBit 4 && mv.testBit 5) ||
                 (mv.testBit 2 && mv.testBit 3 && mv.testBit 5)) = true := by
      rw [htb ⟨0, by omega⟩, htb ⟨1, by omega⟩, htb ⟨2, by omega⟩,
          htb ⟨3, by omega⟩, htb ⟨4, by omega⟩, htb ⟨5, by omega⟩]
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have hns : ∀ a b c : Fin 6, ¬ ({a, b, c} : Finset (Fin 6)) ⊆ S → (a ∉ S ∨ b ∉ S ∨ c ∉ S) := fun a b c hn => by
        by_contra hh; push Not at hh; exact hn fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> tauto
      have t1 := hns 0 1 3 (fun h => htr4 (Or.inl h))
      have t2 := hns 1 2 4 (fun h => htr4 (Or.inr (Or.inl h)))
      have t3 := hns 0 4 5 (fun h => htr4 (Or.inr (Or.inr (Or.inl h))))
      have t4 := hns 2 3 5 (fun h => htr4 (Or.inr (Or.inr (Or.inr h))))
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (((⟨⟨h0, h1⟩, h3⟩ | ⟨⟨h1, h2⟩, h4⟩) | ⟨⟨h0, h4⟩, h5⟩) | ⟨⟨h2, h3⟩, h5⟩)
      · rcases t1 with h | h | h <;> exact h (by simpa using (by assumption : _))
      · rcases t2 with h | h | h <;> exact h (by simpa using (by assumption : _))
      · rcases t3 with h | h | h <;> exact h (by simpa using (by assumption : _))
      · rcases t4 with h | h | h <;> exact h (by simpa using (by assumption : _))
    have hmem := h3_bit ⟨mv, hmlt⟩ hcard_b hnt
    have hSeq : ∀ k ∈ ([7, 19, 35, 13, 21, 37, 25, 41, 14, 38, 26, 42, 50, 28, 52, 56] : List Nat),
        mv = k → S = Finset.univ.filter (fun i : Fin 6 => k.testBit i.val = true) := fun k _ hk => by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hk, htb i, decide_eq_true_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · have hS : S = {0,1,2} := by rw [hSeq 7  (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,1,4} := by rw [hSeq 19 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,1,5} := by rw [hSeq 35 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,2,3} := by rw [hSeq 13 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,2,4} := by rw [hSeq 21 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,2,5} := by rw [hSeq 37 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,3,4} := by rw [hSeq 25 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {0,3,5} := by rw [hSeq 41 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {1,2,3} := by rw [hSeq 14 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {1,2,5} := by rw [hSeq 38 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {1,3,4} := by rw [hSeq 26 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {1,3,5} := by rw [hSeq 42 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {1,4,5} := by rw [hSeq 50 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {2,3,4} := by rw [hSeq 28 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {2,4,5} := by rw [hSeq 52 (by simp) hk]; decide
      simp [hS]
    · have hS : S = {3,4,5} := by rw [hSeq 56 (by simp) hk]; decide
      simp [hS]
  · rcases h4 S c4 htr4 with rfl | rfl | rfl
    · exfalso; exact htr (by tauto)
    · tauto
    · tauto

set_option maxHeartbeats 800000 in
/-- **Appendix B.2 (Ordinary integer shift count, `eq:linearcount`)**:
For `q = 1` the count is `0`; for `q ≥ 2` it is `q^4 - 6q^3 + 19q^2 - 32q + 22`. -/
theorem appendixB2_ordinary_shift :
    (ordinaryShiftWords 1).card = 0 ∧
    ∀ q : ℕ, 2 ≤ q →
      ((ordinaryShiftWords q).card : ℤ)
        = (q : ℤ) ^ 4 - 6 * (q : ℤ) ^ 3 + 19 * (q : ℤ) ^ 2 - 32 * (q : ℤ) + 22 := by
  refine ⟨by decide, fun q hq => ?_⟩
  have heq : ordinaryShiftWords q =
      Finset.univ.filter (fun w => ∀ i : Fin 6, w ∉ ordBadEvent q i) := by
    ext w; simp only [ordinaryShiftWords, ordBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  rw [heq, card_avoid_all_six (ordBadEvent q)]
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  let c4 := ordC4; let c3 := ordC3; let c2 := ordC2; let c1 := ordC1; let c0 := ordC0
  let spanVal := ordSpanVal q
  have hval : ∀ S : Finset (Fin 6),
      ((Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ S, w ∈ ordBadEvent q i)).card : ℤ) = spanVal S := by
    intro S
    have hmem : ∀ w : Fin 4 → Fin q,
        (∀ i ∈ S, w ∈ ordBadEvent q i) ↔
        ((0 ∈ S → (w 0).val = (w 1).val) ∧ (1 ∈ S → (w 1).val = (w 2).val) ∧
         (2 ∈ S → (w 2).val = (w 3).val) ∧ (3 ∈ S → (w 0).val + 1 = (w 2).val) ∧
         (4 ∈ S → (w 1).val + 1 = (w 3).val) ∧ (5 ∈ S → (w 0).val + 2 = (w 3).val)) := by
      intro w; simp only [ordBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
      · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i hi
        fin_cases i <;> [exact h0 hi; exact h1 hi; exact h2 hi; exact h3 hi; exact h4 hi; exact h5 hi]
    -- Helper for 1-edge sets with offset `s`
    have h1edge : ∀ (i0 i1 i2 i3 : Fin 4) (s : ℕ) (hs : s ≤ 2),
        [i0, i1, i2, i3].Nodup →
        ((Finset.univ.filter (fun w : Fin 4 → Fin q => (w i0).val + s = (w i1).val)).card : ℤ)
          = (q : ℤ) ^ 3 - (s : ℤ) * (q : ℤ) ^ 2 := by
      intro i0 i1 i2 i3 s hs hnd
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      have hcov : ∀ j : Fin 4, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 := fun j => by
        have hc : ({i0, i1, i2, i3} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2,
            hnd'.2.1.1, hnd'.2.1.2, hnd'.2.2.1]
        have hu : ({i0, i1, i2, i3} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hc])
        have hm : j ∈ ({i0, i1, i2, i3} : Finset (Fin 4)) := by rw [hu]; simp
        simpa using hm
      have hnat : (Finset.univ.filter (fun w : Fin 4 → Fin q => (w i0).val + s = (w i1).val)).card
          = (q - s) * q ^ 2 := by
        refine (Finset.card_bij (fun (t : Fin (q - s) × Fin q × Fin q) _ =>
            fun j : Fin 4 =>
              if j = i0 then ⟨t.1.val, by omega⟩
              else if j = i1 then ⟨t.1.val + s, by omega⟩
              else if j = i2 then t.2.1
              else t.2.2) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring)
        · intro t _; simp [Ne.symm hnd'.1.1]
        · intro t1 _ t2 _ hEq
          have e0 := congrArg Fin.val (congrFun hEq i0); simp at e0
          have e2 := congrFun hEq i2; simp [Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1] at e2
          have e3 := congrFun hEq i3; simp [Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1] at e3
          exact Prod.ext (Fin.ext e0) (Prod.ext e2 e3)
        · intro w hw
          have hv := (Finset.mem_filter.mp hw).2
          refine ⟨(⟨(w i0).val, by omega⟩, w i2, w i3), Finset.mem_univ _, ?_⟩
          funext j
          rcases hcov j with rfl | rfl | rfl | rfl
          · simp
          · ext; simp [Ne.symm hnd'.1.1, hv]
          · simp [Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1]
          · simp [Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1]
      have hsq : s ≤ q := by omega
      rw [hnat]; push_cast [Nat.cast_sub hsq]; ring
    -- Helper for 2-edge tree (span s ≤ 2) + 1 free vertex
    have h2adj : ∀ (a b c d : Fin 4) (cb cc : ℤ) (s : ℕ) (hs : s ≤ 2),
        [a, b, c, d].Nodup →
        min (min 0 cb) cc = 0 → max (max 0 cb) cc = s →
        ((Finset.univ.filter (fun w : Fin 4 → Fin q =>
            ((w b).val : ℤ) - (w a).val = cb ∧ ((w c).val : ℤ) - (w a).val = cc)).card : ℤ)
          = (q : ℤ) ^ 2 - (s : ℤ) * q := by
      intro a b c d cb cc s hs hnd hmin hmax
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      have hcov : ∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d := fun j => by
        have hc : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2,
            hnd'.2.1.1, hnd'.2.1.2, hnd'.2.2.1]
        have hu : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hc])
        have hm : j ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hu]; simp
        simpa using hm
      have hcb0 : 0 ≤ cb := by omega
      have hcc0 : 0 ≤ cc := by omega
      have hcbs : cb ≤ s := by omega
      have hccs : cc ≤ s := by omega
      have hnat : (Finset.univ.filter (fun w : Fin 4 → Fin q =>
            ((w b).val : ℤ) - (w a).val = cb ∧ ((w c).val : ℤ) - (w a).val = cc)).card
          = (q - s) * q := by
        refine (Finset.card_bij (fun (t : Fin (q - s) × Fin q) _ =>
            fun j : Fin 4 =>
              if j = a then ⟨t.1.val, by omega⟩
              else if j = b then ⟨(t.1.val + cb).toNat, by omega⟩
              else if j = c then ⟨(t.1.val + cc).toNat, by omega⟩
              else t.2) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
        · intro t _; simp [Ne.symm hnd'.1.1, Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1]
          exact ⟨by omega, by omega⟩
        · intro t1 _ t2 _ hEq
          have e0 := congrArg Fin.val (congrFun hEq a); simp at e0
          have e3 := congrFun hEq d; simp [Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1] at e3
          exact Prod.ext (Fin.ext e0) e3
        · intro w hw
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
          have hlt : (w a).val < q - s := by
            have := (w a).isLt; have := (w b).isLt; have := (w c).isLt; omega
          refine ⟨(⟨(w a).val, hlt⟩, w d), Finset.mem_univ _, ?_⟩
          funext j
          rcases hcov j with rfl | rfl | rfl | rfl
          · simp
          · ext; simp [Ne.symm hnd'.1.1]; zify; rw [Int.toNat_of_nonneg (by omega)]; omega
          · ext; simp [Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1]; zify; rw [Int.toNat_of_nonneg (by omega)]; omega
          · simp [Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1]
      have hsq : s ≤ q := by omega
      rw [hnat]; push_cast [Nat.cast_sub hsq]; ring
    -- Helper for disjoint pairs: `(w a + sa = w b) ∧ (w c + sc = w d)`
    have h2disj : ∀ (a b c d : Fin 4) (sa sc : ℕ), sa ≤ 2 → sc ≤ 2 →
        [a, b, c, d].Nodup →
        ((Finset.univ.filter (fun w : Fin 4 → Fin q =>
            (w a).val + sa = (w b).val ∧ (w c).val + sc = (w d).val)).card : ℤ)
          = ((q : ℤ) - sa) * ((q : ℤ) - sc) := by
      intro a b c d sa sc hsa hsc hnd
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      have hcov : ∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d := fun j => by
        have hc : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2,
            hnd'.2.1.1, hnd'.2.1.2, hnd'.2.2.1]
        have hu : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hc])
        have hm : j ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hu]; simp
        simpa using hm
      have hnat : (Finset.univ.filter (fun w : Fin 4 → Fin q =>
            (w a).val + sa = (w b).val ∧ (w c).val + sc = (w d).val)).card
          = (q - sa) * (q - sc) := by
        refine (Finset.card_bij (fun (t : Fin (q - sa) × Fin (q - sc)) _ =>
            fun j : Fin 4 =>
              if j = a then ⟨t.1.val, by omega⟩
              else if j = b then ⟨t.1.val + sa, by omega⟩
              else if j = c then ⟨t.2.val, by omega⟩
              else ⟨t.2.val + sc, by omega⟩) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
        · intro t _; simp [Ne.symm hnd'.1.1, Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1, Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1]
        · intro t1 _ t2 _ hEq
          have e0 := congrArg Fin.val (congrFun hEq a); simp at e0
          have e2 := congrArg Fin.val (congrFun hEq c); simp [Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1] at e2
          exact Prod.ext (Fin.ext e0) (Fin.ext e2)
        · intro w hw
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
          refine ⟨(⟨(w a).val, by omega⟩, ⟨(w c).val, by omega⟩), Finset.mem_univ _, ?_⟩
          funext j
          rcases hcov j with rfl | rfl | rfl | rfl
          · simp
          · ext; simp [Ne.symm hnd'.1.1, h1]
          · simp [Ne.symm hnd'.1.2.1, Ne.symm hnd'.2.1.1]
          · ext; simp [Ne.symm hnd'.1.2.2, Ne.symm hnd'.2.1.2, Ne.symm hnd'.2.2.1, h2]
      have hq1 : sa ≤ q := by omega
      have hq2 : sc ≤ q := by omega
      rw [hnat]; push_cast [Nat.cast_sub hq1, Nat.cast_sub hq2]; ring
    have hsp_eq : ∀ (a4 a3 a2 a1 a0 : ℤ),
        ordC4 S = a4 → ordC3 S = a3 → ordC2 S = a2 → ordC1 S = a1 → ordC0 S = a0 →
        spanVal S = a4 * (q : ℤ) ^ 4 + a3 * (q : ℤ) ^ 3 + a2 * (q : ℤ) ^ 2 + a1 * (q : ℤ) + a0 :=
      fun _ _ _ _ _ h4 h3 h2 h1 h0 => by simp [spanVal, ordSpanVal, h4, h3, h2, h1, h0]
    -- Case split by triangle / empty / size
    by_cases h0 : S = ∅
    · subst h0
      rw [show (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ (∅ : Finset (Fin 6)), w ∈ ordBadEvent q i)).card = q ^ 4 by
        rw [Finset.filter_true_of_mem (fun _ _ => by simp), Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin],
        hsp_eq 1 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]
      push_cast; ring
    by_cases htr : ({0, 1, 3} : Finset (Fin 6)) ⊆ S ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
        ({0, 4, 5} : Finset (Fin 6)) ⊆ S ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ S ∨
        ({0, 1, 2, 5} : Finset (Fin 6)) ⊆ S
    · have hempty : (Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ S, w ∈ ordBadEvent q i)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        have h := (hmem w).mp (Finset.mem_filter.mp hw).2
        rcases htr with hs | hs | hs | hs | hs
        · have := h.1 (hs (by decide)); have := h.2.1 (hs (by decide)); have := h.2.2.2.1 (hs (by decide)); omega
        · have := h.2.1 (hs (by decide)); have := h.2.2.1 (hs (by decide)); have := h.2.2.2.2.1 (hs (by decide)); omega
        · have := h.1 (hs (by decide)); have := h.2.2.2.2.1 (hs (by decide)); have := h.2.2.2.2.2 (hs (by decide)); omega
        · have := h.2.2.1 (hs (by decide)); have := h.2.2.2.1 (hs (by decide)); have := h.2.2.2.2.2 (hs (by decide)); omega
        · have := h.1 (hs (by decide)); have := h.2.1 (hs (by decide)); have := h.2.2.1 (hs (by decide)); have := h.2.2.2.2.2 (hs (by decide)); omega
      have hcz : ordC4 S = 0 ∧ ordC3 S = 0 ∧ ordC2 S = 0 ∧ ordC1 S = 0 ∧ ordC0 S = 0 := by
        have hdec : ∀ T : Finset (Fin 6),
            (({0, 1, 3} : Finset (Fin 6)) ⊆ T ∨ ({1, 2, 4} : Finset (Fin 6)) ⊆ T ∨
             ({0, 4, 5} : Finset (Fin 6)) ⊆ T ∨ ({2, 3, 5} : Finset (Fin 6)) ⊆ T ∨
             ({0, 1, 2, 5} : Finset (Fin 6)) ⊆ T) →
            ordC4 T = 0 ∧ ordC3 T = 0 ∧ ordC2 T = 0 ∧ ordC1 T = 0 ∧ ordC0 T = 0 := by decide
        exact hdec S htr
      rw [hempty]; dsimp [spanVal, ordSpanVal]; rw [hcz.1, hcz.2.1, hcz.2.2.1, hcz.2.2.2.1, hcz.2.2.2.2]; norm_num
    -- Remaining 39 valid nonempty subsets (6 + 15 + 16 + 2 = 39)
    have hrem := ord_rem_cases S h0 htr
    have hcongr_set : ∀ (P : (Fin 4 → Fin q) → Prop) [DecidablePred P],
        (∀ w, (∀ i ∈ S, w ∈ ordBadEvent q i) ↔ P w) →
        Finset.univ.filter (fun w : Fin 4 → Fin q => ∀ i ∈ S, w ∈ ordBadEvent q i) =
        Finset.univ.filter P := fun P _ h => by ext w; simp [h w]
    rcases hrem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    -- 6 singletons
    · rw [hcongr_set (fun w => (w 0).val + 0 = (w 1).val) (fun w => by simp [ordBadEvent]), h1edge 0 1 2 3 0 (by omega) (by decide), hsp_eq 0 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 1).val + 0 = (w 2).val) (fun w => by simp [ordBadEvent]), h1edge 1 2 0 3 0 (by omega) (by decide), hsp_eq 0 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 2).val + 0 = (w 3).val) (fun w => by simp [ordBadEvent]), h1edge 2 3 0 1 0 (by omega) (by decide), hsp_eq 0 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 0).val + 1 = (w 2).val) (fun w => by simp [ordBadEvent]), h1edge 0 2 1 3 1 (by omega) (by decide), hsp_eq 0 1 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 1).val + 1 = (w 3).val) (fun w => by simp [ordBadEvent]), h1edge 1 3 0 2 1 (by omega) (by decide), hsp_eq 0 1 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 0).val + 2 = (w 3).val) (fun w => by simp [ordBadEvent]), h1edge 0 3 1 2 2 (by omega) (by decide), hsp_eq 0 1 (-2) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    -- 12 adjacent pairs
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 ∧ ((w 2).val : ℤ) - (w 0).val = 0) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 2 3 0 0 0 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 1).val = 0 ∧ ((w 3).val : ℤ) - (w 1).val = 0) (fun w => by simp [ordBadEvent]; omega),
        h2adj 1 2 3 0 0 0 0 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 2 3 0 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 ∧ ((w 2).val : ℤ) - (w 0).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 2 3 1 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 1).val = 0 ∧ ((w 3).val : ℤ) - (w 1).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 1 2 3 0 0 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 1).val = 1 ∧ ((w 3).val : ℤ) - (w 1).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 1 2 3 0 1 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 3 2 0 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 0).val = 1 ∧ ((w 3).val : ℤ) - (w 0).val = 1) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 2 3 1 1 1 1 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 3 2 0 2 2 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-2) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 0).val = 2 ∧ ((w 3).val : ℤ) - (w 0).val = 2) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 2 3 1 2 2 2 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-2) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 2).val : ℤ) - (w 0).val = 1 ∧ ((w 3).val : ℤ) - (w 0).val = 2) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 2 3 1 1 2 2 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-2) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 ∧ ((w 3).val : ℤ) - (w 0).val = 2) (fun w => by simp [ordBadEvent]; omega),
        h2adj 0 1 3 2 1 2 2 (by omega) (by decide) (by norm_num) (by norm_num), hsp_eq 0 0 1 (-2) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    -- 3 disjoint pairs
    · rw [hcongr_set (fun w => (w 0).val + 0 = (w 1).val ∧ (w 2).val + 0 = (w 3).val) (fun w => by simp [ordBadEvent]),
        h2disj 0 1 2 3 0 0 (by omega) (by omega) (by decide), hsp_eq 0 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 0).val + 1 = (w 2).val ∧ (w 1).val + 1 = (w 3).val) (fun w => by simp [ordBadEvent]),
        h2disj 0 2 1 3 1 1 (by omega) (by omega) (by decide), hsp_eq 0 0 1 (-2) 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => (w 1).val + 0 = (w 2).val ∧ (w 0).val + 2 = (w 3).val) (fun w => by simp [ordBadEvent]),
        h2disj 1 2 0 3 0 2 (by omega) (by omega) (by decide), hsp_eq 0 0 1 (-2) 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    -- 16 spanning trees
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 0 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 0 0 0 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 0 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 2 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 2 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 2 2 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 0 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 2 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 2 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 2 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 2 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    -- 2 consistent 4-cycles: {0,2,3,4} (span 1) and {1,3,4,5} (span 2)
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 0 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 1 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 0 1 1 1 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
    · rw [hcongr_set (fun w => ((w 1).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 2).val : ℤ) - (w 0).val = 1 - 0 ∧ ((w 3).val : ℤ) - (w 0).val = 2 - 0) (fun w => by simp [ordBadEvent]; omega),
        card_ord_span hq 0 1 1 2 2 (by omega) (by norm_num) (by norm_num), hsp_eq 0 0 0 1 (-2) (by decide) (by decide) (by decide) (by decide) (by decide)]; ring
  simp_rw [hval]
  have hpt : ∀ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * spanVal S =
      ((-1 : ℤ) ^ S.card * ordC4 S) * (q : ℤ) ^ 4 +
      ((-1 : ℤ) ^ S.card * ordC3 S) * (q : ℤ) ^ 3 +
      ((-1 : ℤ) ^ S.card * ordC2 S) * (q : ℤ) ^ 2 +
      ((-1 : ℤ) ^ S.card * ordC1 S) * (q : ℤ) +
      ((-1 : ℤ) ^ S.card * ordC0 S) := fun S => by dsimp [spanVal, ordSpanVal]; ring
  have ha4 : (∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * ordC4 S) = 1 := by decide
  have ha3 : (∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * ordC3 S) = -6 := by decide
  have ha2 : (∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * ordC2 S) = 19 := by decide
  have ha1 : (∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * ordC1 S) = -32 := by decide
  have ha0 : (∑ S : Finset (Fin 6), (-1 : ℤ) ^ S.card * ordC0 S) = 22 := by decide
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [ha4, ha3, ha2, ha1, ha0]; ring

/-! ### Section B.3: Finite permutation check for `k = 5, q = 4` (pure-kernel `decide`) -/

/-- Allowed 5-tuples `(w 0, ..., w 4) ∈ (Fin 4)^5` for label maps `L = [id, L1, L2, L3]`:
for all `i < j`, `L[j-1](w i) ≠ L[i](w j)`. -/
def perm5_4_words (L1 L2 L3 : Equiv.Perm (Fin 4)) : Finset (Fin 5 → Fin 4) :=
  let L : Fin 4 → Equiv.Perm (Fin 4) := ![1, L1, L2, L3]
  Finset.univ.filter fun w =>
    ∀ (i j : Fin 5) (hij : i < j),
      L ⟨j.val - 1, by have := j.isLt; omega⟩ (w i) ≠ L ⟨i.val, by have : i.val < j.val := hij; have := j.isLt; omega⟩ (w j)

/-- Conjugation invariance of `perm5_4_words`. -/
lemma perm5_4_words_conj_card (g L1 L2 L3 : Equiv.Perm (Fin 4)) :
    (perm5_4_words (g * L1 * g⁻¹) (g * L2 * g⁻¹) (g * L3 * g⁻¹)).card =
    (perm5_4_words L1 L2 L3).card := by
  have hL : ∀ (idx : Fin 4) (x : Fin 4),
      (![(1 : Equiv.Perm (Fin 4)), g * L1 * g⁻¹, g * L2 * g⁻¹, g * L3 * g⁻¹] idx) (g x) =
      g ((![(1 : Equiv.Perm (Fin 4)), L1, L2, L3] idx) x) := fun idx x => by
    fin_cases idx <;> simp [Equiv.Perm.mul_apply]
  refine (Finset.card_bij (fun w _ => fun i : Fin 5 => g (w i)) ?_ ?_ ?_).symm
  · intro w hw
    simp only [perm5_4_words, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i j hij
    rw [hL, hL]
    exact fun heq => hw i j hij (g.injective heq)
  · intro w1 _ w2 _ hEq; funext i; exact g.injective (congrFun hEq i)
  · intro w hw
    simp only [perm5_4_words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨fun i => g⁻¹ (w i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij heq => ?_⟩,
      funext fun i => by simp⟩
    have := hw i j hij
    rw [show w i = g (g⁻¹ (w i)) by simp, show w j = g (g⁻¹ (w j)) by simp, hL, hL] at this
    exact this (congrArg g heq)

/-- All 24 permutations of `Fin 4` encoded as 4-tuples `(a0, a1, a2, a3)`. -/
def allPerms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

/-- Apply a 4-tuple representation of a permutation of `Fin 4`. -/
def appP (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i with
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

/-- 4-bitmask representing `perm(i)` for `i ∈ Fin 4`. -/
def bitOf (c : Fin 4) : Nat := 1 <<< c.val

/-- Fast pure-kernel evaluator for `perm5_4_words` count using 4-bitmasks. -/
def count54 (p1 p2 p3 : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Nat :=
  let m1 (x : Fin 4) := bitOf (appP p1 x)
  let m2 (x : Fin 4) := bitOf (appP p2 x)
  let m3 (x : Fin 4) := bitOf (appP p3 x)
  -- For a word `(a, b, c, d, e)`:
  -- `j=1`: `a ≠ b`
  -- `j=2`: `p1 a ≠ c ∧ b ≠ c`
  -- `j=3`: `p2 a ≠ d ∧ p2 b ≠ p1 d ∧ c ≠ d`
  -- `j=4`: `p3 a ≠ e ∧ p3 b ≠ p1 e ∧ p3 c ≠ p2 e ∧ d ≠ e`
  let inv1 (c : Fin 4) :=
    if p1.1 == c then bitOf 0 else if p1.2.1 == c then bitOf 1
    else if p1.2.2.1 == c then bitOf 2 else bitOf 3
  let inv2 (c : Fin 4) :=
    if p2.1 == c then bitOf 0 else if p2.2.1 == c then bitOf 1
    else if p2.2.2.1 == c then bitOf 2 else bitOf 3
  let inv3 (c : Fin 4) :=
    if p3.1 == c then bitOf 0 else if p3.2.1 == c then bitOf 1
    else if p3.2.2.1 == c then bitOf 2 else bitOf 3
  let pop4 (m : Nat) : Nat :=
    (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)
  let sum4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3
  sum4 fun a =>
    let f0 := bitOf a
    let f1 := m1 a
    let f2 := bitOf (appP p2 a)
    let f3 := bitOf (appP p3 a)
    sum4 fun b =>
      if b == a then 0 else
      let banC := f1 ||| bitOf b
      let banD_ab := f2 ||| inv1 (appP p2 b)
      let banE_ab := f3 ||| inv1 (appP p3 b)
      sum4 fun c =>
        if (banC &&& bitOf c) != 0 then 0 else
        let banD := banD_ab ||| bitOf c
        let banE_abc := banE_ab ||| inv2 (appP p3 c)
        sum4 fun d =>
          if (banD &&& bitOf d) != 0 then 0 else
          let banE := banE_abc ||| bitOf d
          pop4 (15 &&& (15 - (banE &&& 15)))

/-- Fast check over one conjugacy class representative `p1`:
`∀ p2 ∈ allPerms4, ∀ p3 ∈ allPerms4, count54 p1 p2 p3 < 124`. -/
def allLt124 (p1 : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  allPerms4.all fun p2 => allPerms4.all fun p3 => count54 p1 p2 p3 < 124

/-- Exact check for the double-transposition class representative `p1 = (1, 0, 3, 2)`. -/
def checkDTrans : Bool :=
  let rep2 : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (1, 0, 3, 2)
  let id4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
  allPerms4.all fun p2 => allPerms4.all fun p3 =>
    let c := count54 rep2 p2 p3
    if p2 == id4 && p3 == rep2 then c == 124 else c < 124

-- Pure-kernel verification over all 5 conjugacy classes of `S_4` (zero `native_decide`!).
private lemma class_id : allLt124 (0, 1, 2, 3) = true := by decide
private lemma class_trans : allLt124 (1, 0, 2, 3) = true := by decide
private lemma class_dtrans : checkDTrans = true := by decide
private lemma class_3cyc : allLt124 (1, 2, 0, 3) = true := by decide
private lemma class_4cyc : allLt124 (1, 2, 3, 0) = true := by decide

/-- Convert a permutation of `Fin 4` to its 4-tuple representation. -/
def permToTuple (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma permToTuple_mem_allPerms4 (σ : Equiv.Perm (Fin 4)) :
    permToTuple σ ∈ allPerms4 := by
  have h : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a, b, c, d) ∈ allPerms4 := by decide
  exact h _ _ _ _
    (fun he => absurd (σ.injective he) (by decide))
    (fun he => absurd (σ.injective he) (by decide))
    (fun he => absurd (σ.injective he) (by decide))
    (fun he => absurd (σ.injective he) (by decide))
    (fun he => absurd (σ.injective he) (by decide))
    (fun he => absurd (σ.injective he) (by decide))

private lemma perm_eq_of_tuple_eq {σ τ : Equiv.Perm (Fin 4)}
    (h : permToTuple σ = permToTuple τ) : σ = τ := by
  ext x; fin_cases x
  · exact congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.1.val) h
  · exact congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.1.val) h
  · exact congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.1.val) h
  · exact congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.2.val) h

private lemma appP_permToTuple (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    appP (permToTuple σ) i = σ i := by
  fin_cases i <;> rfl

private lemma count54_eq_card (L1 L2 L3 : Equiv.Perm (Fin 4)) :
    (perm5_4_words L1 L2 L3).card =
      count54 (permToTuple L1) (permToTuple L2) (permToTuple L3) := by
  have hinv_iff : ∀ (σ : Equiv.Perm (Fin 4)) (x c : Fin 4),
      (((if (permToTuple σ).1 == c then bitOf 0
         else if (permToTuple σ).2.1 == c then bitOf 1
         else if (permToTuple σ).2.2.1 == c then bitOf 2
         else bitOf 3) &&& bitOf x) != 0) = true ↔ σ x = c := by
    intro σ x c
    have hcases : (σ 0 = c) ∨ (σ 1 = c) ∨ (σ 2 = c) ∨ (σ 3 = c) := by
      have := σ.surjective c; obtain ⟨y, rfl⟩ := this; fin_cases y <;> simp
    have hbit : ∀ x y : Fin 4, ((bitOf y &&& bitOf x) != 0) = true ↔ y = x := by decide
    dsimp [permToTuple]
    by_cases h0 : σ 0 = c
    · simp only [beq_iff_eq.mpr h0, ↓reduceIte, hbit x]
      exact ⟨fun he => he ▸ h0, fun he => σ.injective (h0.trans he.symm)⟩
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : σ 1 = c
      · simp only [beq_iff_eq.mpr h1, ↓reduceIte, hbit x]
        exact ⟨fun he => he ▸ h1, fun he => σ.injective (h1.trans he.symm)⟩
      · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : σ 2 = c
        · simp only [beq_iff_eq.mpr h2, ↓reduceIte, hbit x]
          exact ⟨fun he => he ▸ h2, fun he => σ.injective (h2.trans he.symm)⟩
        · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte, hbit x]
          have h3 : σ 3 = c := by rcases hcases with h | h | h | h <;> first | exact absurd h h0 | exact absurd h h1 | exact absurd h h2 | exact h
          exact ⟨fun he => he ▸ h3, fun he => σ.injective (h3.trans he.symm)⟩
  have hpop4 : ∀ (m : Nat),
      ((m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)) =
      (Finset.univ.filter fun e : Fin 4 => (m &&& bitOf e) != 0).card := by
    intro m
    have h0 : ∀ n : Nat, (n &&& 1) = (if (n &&& 1) != 0 then 1 else 0) := fun n => by
      have : n &&& 1 = 0 ∨ n &&& 1 = 1 := by
        have := Nat.and_le_right (n := n) (m := 1); omega
      rcases this with h | h <;> simp [h]
    have h1 : ∀ (k : Fin 4), ((m >>> k.val) &&& 1) = (if (m &&& bitOf k) != 0 then 1 else 0) := fun k => by
      rw [h0]; congr 1
      have : ∀ x : Nat, ((x >>> k.val) &&& 1 != 0) = (x &&& (1 <<< k.val) != 0) := by
        intro x
        have hL : ∀ n : Nat, (n &&& 1 != 0) = n.testBit 0 := fun n => by
          rw [Nat.and_one_is_mod, Nat.testBit_zero]
          by_cases h : n % 2 = 0
          · simp [h]
          · have h1 : n % 2 = 1 := by omega
            simp [h1]
        have hR : ∀ n : Nat, (n &&& (1 <<< k.val) != 0) = n.testBit k.val := fun n => by
          rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, Nat.eq_iff_testBit_eq]; push Not
          constructor
          · rintro ⟨j, hj⟩
            rw [Nat.zero_testBit, Bool.ne_false_iff, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow, Bool.and_eq_true] at hj
            have hkj : k.val = j := by simpa using hj.2
            exact hkj ▸ hj.1
          · intro ht
            refine ⟨k.val, ?_⟩
            rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow_self, ht]; decide
        rw [hL, hR, Nat.testBit_shiftRight, add_zero]
      rw [show (1 <<< k.val) = bitOf k by rfl] at this
      exact congrArg (fun b => b = true) (this m)
    have hsum : (Finset.univ.filter fun e : Fin 4 => (m &&& bitOf e) != 0).card =
        ∑ e : Fin 4, if (m &&& bitOf e) != 0 then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, Fin.sum_univ_four, ← h1 0, ← h1 1, ← h1 2, ← h1 3]; simp
  have hword_card : (perm5_4_words L1 L2 L3).card =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4,
        if (b ≠ a ∧ L1 a ≠ c ∧ b ≠ c ∧ L2 a ≠ d ∧ L2 b ≠ L1 d ∧ c ≠ d ∧
            L3 a ≠ e ∧ L3 b ≠ L1 e ∧ L3 c ≠ L2 e ∧ d ≠ e) then 1 else 0 := by
    let P (w : Fin 5 → Fin 4) : Prop :=
      w 1 ≠ w 0 ∧ L1 (w 0) ≠ w 2 ∧ w 1 ≠ w 2 ∧ L2 (w 0) ≠ w 3 ∧ L2 (w 1) ≠ L1 (w 3) ∧
      w 2 ≠ w 3 ∧ L3 (w 0) ≠ w 4 ∧ L3 (w 1) ≠ L1 (w 4) ∧ L3 (w 2) ≠ L2 (w 4) ∧ w 3 ≠ w 4
    have hset : perm5_4_words L1 L2 L3 = Finset.univ.filter P := by
      ext w; simp only [perm5_4_words, Finset.mem_filter, Finset.mem_univ, true_and, P]
      constructor
      · intro h
        exact ⟨Ne.symm (by simpa using h 0 1 (by decide)), by simpa using h 0 2 (by decide), by simpa using h 1 2 (by decide),
          by simpa using h 0 3 (by decide), by simpa using h 1 3 (by decide), by simpa using h 2 3 (by decide),
          by simpa using h 0 4 (by decide), by simpa using h 1 4 (by decide), by simpa using h 2 4 (by decide), by simpa using h 3 4 (by decide)⟩
      · rintro ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h34⟩ i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        · simpa using h01.symm
        · simpa using h02
        · simpa using h03
        · simpa using h04
        · simpa using h12
        · simpa using h13
        · simpa using h14
        · simpa using h23
        · simpa using h24
        · simpa using h34
    rw [hset, Finset.card_eq_sum_ones,
      show ∑ x ∈ Finset.univ.filter P, (1 : Nat) = ∑ w : Fin 5 → Fin 4, if P w then 1 else 0 by rw [Finset.sum_filter]]
    have heq_f : (Finset.univ : Finset (Fin 5 → Fin 4)) =
        (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)).image
          (fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨(w 0, w 1, w 2, w 3, w 4), by ext i; fin_cases i <;> rfl⟩
    have hinj : Set.InjOn (fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
        ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2])
        ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4)) : Set _) := fun t1 _ t2 _ h => by
      exact Prod.ext (by simpa using congrFun h 0) (Prod.ext (by simpa using congrFun h 1)
        (Prod.ext (by simpa using congrFun h 2) (Prod.ext (by simpa using congrFun h 3)
          (by simpa using congrFun h 4))))
    rw [heq_f, Finset.sum_image hinj]
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hword_card]
  have hcnt_eq : count54 (permToTuple L1) (permToTuple L2) (permToTuple L3) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if b == a then 0 else
        ∑ c : Fin 4,
          if ((bitOf (appP (permToTuple L1) a) ||| bitOf b) &&& bitOf c) != 0 then 0 else
          ∑ d : Fin 4,
            if ((bitOf (appP (permToTuple L2) a) |||
                 (if (permToTuple L1).1 == appP (permToTuple L2) b then bitOf 0
                  else if (permToTuple L1).2.1 == appP (permToTuple L2) b then bitOf 1
                  else if (permToTuple L1).2.2.1 == appP (permToTuple L2) b then bitOf 2 else bitOf 3) |||
                 bitOf c) &&& bitOf d) != 0 then 0 else
            let banE := bitOf (appP (permToTuple L3) a) |||
                (if (permToTuple L1).1 == appP (permToTuple L3) b then bitOf 0
                 else if (permToTuple L1).2.1 == appP (permToTuple L3) b then bitOf 1
                 else if (permToTuple L1).2.2.1 == appP (permToTuple L3) b then bitOf 2 else bitOf 3) |||
                (if (permToTuple L2).1 == appP (permToTuple L3) c then bitOf 0
                 else if (permToTuple L2).2.1 == appP (permToTuple L3) c then bitOf 1
                 else if (permToTuple L2).2.2.1 == appP (permToTuple L3) c then bitOf 2 else bitOf 3) |||
                bitOf d
            (((15 &&& (15 - (banE &&& 15))) &&& 1) +
             (((15 &&& (15 - (banE &&& 15))) >>> 1) &&& 1) +
             (((15 &&& (15 - (banE &&& 15))) >>> 2) &&& 1) +
             (((15 &&& (15 - (banE &&& 15))) >>> 3) &&& 1)) := by
    unfold count54; dsimp only; simp only [Fin.sum_univ_four]
  rw [hcnt_eq]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hba : b = a
  · subst hba; simp
  · simp only [beq_eq_false_iff_ne.mpr hba, Bool.false_eq_true, ↓reduceIte, hba, ne_eq, not_false_eq_true, true_and]
    apply Finset.sum_congr rfl; intro c _
    have hbc_or : (((bitOf (appP (permToTuple L1) a) ||| bitOf b) &&& bitOf c) != 0) = true ↔
        L1 a = c ∨ b = c := by
      rw [Nat.and_or_distrib_right, appP_permToTuple]
      have : ∀ x y z : Fin 4, (((bitOf x &&& bitOf z) ||| (bitOf y &&& bitOf z)) != 0) = true ↔
          x = z ∨ y = z := by decide
      exact this (L1 a) b c
    by_cases hbanC : L1 a = c ∨ b = c
    · rw [if_pos (hbc_or.mpr hbanC)]
      apply Finset.sum_eq_zero; intro d _; apply Finset.sum_eq_zero; intro e _
      rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hbanC.elim h1 h2
    · rw [if_neg (by intro h; exact hbanC (hbc_or.mp h))]
      have h1' : L1 a ≠ c := fun h => hbanC (Or.inl h)
      have h2' : b ≠ c := fun h => hbanC (Or.inr h)
      apply Finset.sum_congr rfl; intro d _
      have hbd_or : (((bitOf (appP (permToTuple L2) a) |||
          (if (permToTuple L1).1 == appP (permToTuple L2) b then bitOf 0
           else if (permToTuple L1).2.1 == appP (permToTuple L2) b then bitOf 1
           else if (permToTuple L1).2.2.1 == appP (permToTuple L2) b then bitOf 2
           else bitOf 3) ||| bitOf c) &&& bitOf d) != 0) = true ↔
          L2 a = d ∨ L1 d = L2 b ∨ c = d := by
        rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, appP_permToTuple, appP_permToTuple]
        have hor : ∀ x y z : Nat, ((x ||| y ||| z) != 0) = true ↔
            (x != 0) = true ∨ (y != 0) = true ∨ (z != 0) = true := fun x y z => by
          simp only [bne_iff_ne, ne_eq, Nat.or_eq_zero_iff]
          rw [not_and_or, not_and_or, or_assoc]
        rw [hor]
        have hb : ∀ x y : Fin 4, ((bitOf x &&& bitOf y) != 0) = true ↔ x = y := by decide
        rw [hb, hb, hinv_iff L1 d (L2 b)]
      by_cases hbanD : L2 a = d ∨ L1 d = L2 b ∨ c = d
      · rw [if_pos (hbd_or.mpr hbanD)]
        apply Finset.sum_eq_zero; intro e _
        rw [if_neg]; rintro ⟨_, _, h3, h4, h5, _⟩
        rcases hbanD with h | h | h
        · exact h3 h
        · exact h4 h.symm
        · exact h5 h
      · rw [if_neg (by intro h; exact hbanD (hbd_or.mp h))]
        have h3' : L2 a ≠ d := fun h => hbanD (Or.inl h)
        have h4' : L2 b ≠ L1 d := fun h => hbanD (Or.inr (Or.inl h.symm))
        have h5' : c ≠ d := fun h => hbanD (Or.inr (Or.inr h))
        rw [hpop4]
        have hsum_e : ∑ e : Fin 4,
            (if L1 a ≠ c ∧ b ≠ c ∧ L2 a ≠ d ∧ L2 b ≠ L1 d ∧ c ≠ d ∧
                L3 a ≠ e ∧ L3 b ≠ L1 e ∧ L3 c ≠ L2 e ∧ d ≠ e then 1 else 0)
            = (Finset.univ.filter fun e : Fin 4 =>
                L3 a ≠ e ∧ L3 b ≠ L1 e ∧ L3 c ≠ L2 e ∧ d ≠ e).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext e; simp [h1', h2', h3', h4', h5']
        rw [hsum_e]
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmask15 : ∀ (ban : Nat) (k : Fin 4),
            (((15 &&& (15 - (ban &&& 15))) &&& (1 <<< k.val)) != 0) = true ↔
            ((ban &&& (1 <<< k.val)) != 0) = false := fun ban k => by
          have hfin : ∀ y : Fin 16, ∀ j : Fin 4,
              (((15 &&& (15 - y.val)) &&& (1 <<< j.val)) != 0) = true ↔
              ((y.val &&& (1 <<< j.val)) != 0) = false := by decide
          have hlt16 : ban &&& 15 < 16 := by
            have := Nat.and_le_right (n := ban) (m := 15); omega
          have heq_b : (ban &&& (1 <<< k.val)) = ((ban &&& 15) &&& (1 <<< k.val)) := by
            have h15 : ∀ j : Fin 4, (15 &&& (1 <<< j.val)) = (1 <<< j.val) := by decide
            rw [Nat.and_assoc, h15 k]
          rw [heq_b]; exact hfin ⟨ban &&& 15, hlt16⟩ k
        have hbe_iff : ∀ e : Fin 4,
            (((15 &&& (15 - ((bitOf (appP (permToTuple L3) a) |||
              (if (permToTuple L1).1 == appP (permToTuple L3) b then bitOf 0
               else if (permToTuple L1).2.1 == appP (permToTuple L3) b then bitOf 1
               else if (permToTuple L1).2.2.1 == appP (permToTuple L3) b then bitOf 2
               else bitOf 3) |||
              (if (permToTuple L2).1 == appP (permToTuple L3) c then bitOf 0
               else if (permToTuple L2).2.1 == appP (permToTuple L3) c then bitOf 1
               else if (permToTuple L2).2.2.1 == appP (permToTuple L3) c then bitOf 2
               else bitOf 3) ||| bitOf d) &&& 15))) &&& bitOf e) != 0) = true ↔
            L3 a ≠ e ∧ L3 b ≠ L1 e ∧ L3 c ≠ L2 e ∧ d ≠ e := by
          intro e
          rw [show bitOf e = 1 <<< e.val from rfl, hmask15 _ e]
          rw [appP_permToTuple, appP_permToTuple, appP_permToTuple]
          have hor4 : ∀ x y z w : Nat, ((x ||| y ||| z ||| w) != 0) = false ↔
              (x != 0) = false ∧ (y != 0) = false ∧ (z != 0) = false ∧ (w != 0) = false := fun x y z w => by
            simp only [bne_eq_false_iff_eq, Nat.or_eq_zero_iff, and_assoc]
          rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, Nat.and_or_distrib_right, hor4]
          have hb_f : ∀ x y : Fin 4, ((bitOf x &&& bitOf y) != 0) = false ↔ x ≠ y := by decide
          rw [show (1 <<< e.val) = bitOf e from rfl, hb_f, hb_f]
          have hi1 : (((if (permToTuple L1).1 == L3 b then bitOf 0
                        else if (permToTuple L1).2.1 == L3 b then bitOf 1
                        else if (permToTuple L1).2.2.1 == L3 b then bitOf 2
                        else bitOf 3) &&& bitOf e) != 0) = false ↔ L3 b ≠ L1 e := by
            constructor
            · intro h heq; exact absurd (h ▸ (hinv_iff L1 e (L3 b)).mpr heq.symm) Bool.false_ne_true
            · intro hne; rw [Bool.eq_false_iff]; intro ht; exact hne ((hinv_iff L1 e (L3 b)).mp ht).symm
          have hi2 : (((if (permToTuple L2).1 == L3 c then bitOf 0
                        else if (permToTuple L2).2.1 == L3 c then bitOf 1
                        else if (permToTuple L2).2.2.1 == L3 c then bitOf 2
                        else bitOf 3) &&& bitOf e) != 0) = false ↔ L3 c ≠ L2 e := by
            constructor
            · intro h heq; exact absurd (h ▸ (hinv_iff L2 e (L3 c)).mpr heq.symm) Bool.false_ne_true
            · intro hne; rw [Bool.eq_false_iff]; intro ht; exact hne ((hinv_iff L2 e (L3 c)).mp ht).symm
          rw [hi1, hi2]
        exact (hbe_iff e).symm

private lemma exists_conj_to_rep (L1 : Equiv.Perm (Fin 4)) :
    ∃ (g : Equiv.Perm (Fin 4)),
      permToTuple (g * L1 * g⁻¹) ∈
        ([(0,1,2,3), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
  have hrep : ∀ p ∈ allPerms4, ∃ g ∈ allPerms4,
      (appP g (appP p 0), appP g (appP p 1), appP g (appP p 2), appP g (appP p 3)) ∈
      ([(0,1,2,3), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0)].map
        (fun r => (appP r (appP g 0), appP r (appP g 1), appP r (appP g 2), appP r (appP g 3)))) := by decide
  obtain ⟨gt, hgt, hconj⟩ := hrep (permToTuple L1) (permToTuple_mem_allPerms4 L1)
  have hnod_b : allPerms4.all (fun t =>
      (appP t 0 != appP t 1) && (appP t 0 != appP t 2) && (appP t 0 != appP t 3) &&
      (appP t 1 != appP t 2) && (appP t 1 != appP t 3) && (appP t 2 != appP t 3)) = true := by decide
  have hnod : ∀ t ∈ allPerms4,
      appP t 0 ≠ appP t 1 ∧ appP t 0 ≠ appP t 2 ∧ appP t 0 ≠ appP t 3 ∧
      appP t 1 ≠ appP t 2 ∧ appP t 1 ≠ appP t 3 ∧ appP t 2 ≠ appP t 3 := fun t ht => by
    have h := List.all_eq_true.mp hnod_b t ht
    simpa [Bool.and_eq_true, bne_iff_ne, and_assoc] using h
  have hinj : Function.Injective (appP gt) := by
    have ⟨h01, h02, h03, h12, h13, h23⟩ := hnod gt hgt
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h h03
    · exact absurd h.symm h01
    · rfl
    · exact absurd h h12
    · exact absurd h h13
    · exact absurd h.symm h02
    · exact absurd h.symm h12
    · rfl
    · exact absurd h h23
    · exact absurd h.symm h03
    · exact absurd h.symm h13
    · exact absurd h.symm h23
    · rfl
  let g : Equiv.Perm (Fin 4) := Equiv.ofBijective (appP gt) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨g, ?_⟩
  simp only [List.mem_map] at hconj
  obtain ⟨r, hr, heq⟩ := hconj
  have htuple : permToTuple (g * L1 * g⁻¹) = r := by
    have happ : ∀ i : Fin 4, (g * L1 * g⁻¹) (g i) = g (L1 i) := fun i => by simp [Equiv.Perm.mul_apply]
    have hEq_i : ∀ i : Fin 4, appP r (g i) = g (L1 i) := fun i => by
      have := congrArg (fun p => appP p i) heq
      fin_cases i
      · change appP r (appP gt 0) = appP gt (L1 0); simpa [appP, permToTuple] using this
      · change appP r (appP gt 1) = appP gt (L1 1); simpa [appP, permToTuple] using this
      · change appP r (appP gt 2) = appP gt (L1 2); simpa [appP, permToTuple] using this
      · change appP r (appP gt 3) = appP gt (L1 3); simpa [appP, permToTuple] using this
    have hfg : ∀ i : Fin 4, (g * L1 * g⁻¹) (g i) = appP r (g i) := fun i => by
      rw [happ]; exact (hEq_i i).symm
    have hsurj : ∀ y : Fin 4, (g * L1 * g⁻¹) y = appP r y := fun y => by
      obtain ⟨i, rfl⟩ := g.surjective y; exact hfg i
    exact Prod.ext (hsurj 0) (Prod.ext (hsurj 1) (Prod.ext (hsurj 2) (hsurj 3)))
  rw [htuple]; exact hr

/-- **Appendix B.3 (`k = 5, q = 4` finite permutation check)**:
Across all `(4!)^3 = 13824` triples `(L1, L2, L3) ∈ S_4^3` (with `L0 = id`):
1. `Pj 5 4 = 124`.
2. Every triple allows at most `124` words.
3. Equality holds iff `L2 = 1`, `L3 = L1`, and `L1` is a fixed-point-free involution.
4. There are exactly `3` maximisers. -/
theorem appendixB3_k5_q4_check :
    Pj 5 4 = 124 ∧
    (∀ L1 L2 L3 : Equiv.Perm (Fin 4), (perm5_4_words L1 L2 L3).card ≤ 124) ∧
    (∀ L1 L2 L3 : Equiv.Perm (Fin 4),
      (perm5_4_words L1 L2 L3).card = 124 ↔
        L2 = 1 ∧ L3 = L1 ∧ (∀ x, L1 x ≠ x) ∧ L1 * L1 = 1) ∧
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      (perm5_4_words p.1 p.2.1 p.2.2).card = 124)).card = 3 := by
  have hPj : Pj 5 4 = 124 := by
    have hs0 : Nat.stirlingSecond 5 0 = 0 := by decide
    have hs1 : Nat.stirlingSecond 5 1 = 1 := by decide
    have hs2 : Nat.stirlingSecond 5 2 = 15 := by decide
    have hs3 : Nat.stirlingSecond 5 3 = 25 := by decide
    have hs4 : Nat.stirlingSecond 5 4 = 10 := by decide
    have hs5 : Nat.stirlingSecond 5 5 = 1 := by decide
    unfold Pj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, hs0, hs1, hs2, hs3, hs4, hs5]
    norm_num
  have hmain : ∀ L1 L2 L3 : Equiv.Perm (Fin 4),
      (perm5_4_words L1 L2 L3).card ≤ 124 ∧
      ((perm5_4_words L1 L2 L3).card = 124 ↔
        L2 = 1 ∧ L3 = L1 ∧ (∀ x, L1 x ≠ x) ∧ L1 * L1 = 1) := by
    intro L1 L2 L3
    obtain ⟨g, hg⟩ := exists_conj_to_rep L1
    have hc_eq := perm5_4_words_conj_card g L1 L2 L3
    rw [← hc_eq, count54_eq_card]
    set L1' := g * L1 * g⁻¹
    set L2' := g * L2 * g⁻¹
    set L3' := g * L3 * g⁻¹
    have h2m := permToTuple_mem_allPerms4 L2'
    have h3m := permToTuple_mem_allPerms4 L3'
    have hlt_use : ∀ r, allLt124 r = true → permToTuple L1' = r →
        count54 (permToTuple L1') (permToTuple L2') (permToTuple L3') < 124 := fun r h1 hr => by
      rw [hr]
      have ha := List.all_eq_true.mp h1 (permToTuple L2') h2m
      have hb := List.all_eq_true.mp ha (permToTuple L3') h3m
      simpa using hb
    have hnot_fpf : ∀ r, r ∈ ([(0,1,2,3), (1,0,2,3), (1,2,0,3), (1,2,3,0)] : List _) →
        permToTuple L1' = r → ¬ ((∀ x, L1 x ≠ x) ∧ L1 * L1 = 1) := by
      intro r hr htup ⟨hder, hinv⟩
      have hder' : ∀ x, L1' x ≠ x := fun x hx =>
        hder (g⁻¹ x) (by
          have h1 : g (L1 (g⁻¹ x)) = g (g⁻¹ x) := by simpa [L1', Equiv.Perm.mul_apply] using hx
          exact g.injective h1)
      have hinv' : L1' * L1' = 1 := by
        apply Equiv.ext; intro x
        have : L1 (L1 (g⁻¹ x)) = g⁻¹ x := congrArg (fun f : Equiv.Perm (Fin 4) => f (g⁻¹ x)) hinv
        change g (L1 (g⁻¹ (g (L1 (g⁻¹ x))))) = x
        have hg1 : ∀ y, g⁻¹ (g y) = y := fun y => congrArg (fun f : Equiv.Perm (Fin 4) => f y) (inv_mul_cancel g)
        have hg2 : ∀ y, g (g⁻¹ y) = y := fun y => congrArg (fun f : Equiv.Perm (Fin 4) => f y) (mul_inv_cancel g)
        rw [hg1, this, hg2]
      have hbad_b : ([(0,1,2,3), (1,0,2,3), (1,2,0,3), (1,2,3,0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).all
          (fun t => !(((appP t 0 != 0) && (appP t 1 != 1) && (appP t 2 != 2) && (appP t 3 != 3)) &&
                      ((appP t (appP t 0) == 0) && (appP t (appP t 1) == 1) &&
                       (appP t (appP t 2) == 2) && (appP t (appP t 3) == 3)))) = true := by decide
      have hbad := List.all_eq_true.mp hbad_b r hr
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hbad
      have h1 : ∀ x : Fin 4, appP r x ≠ x := fun x => by
        rw [← htup, appP_permToTuple]; exact hder' x
      have h2 : ∀ x : Fin 4, appP r (appP r x) = x := fun x => by
        rw [← htup, appP_permToTuple, appP_permToTuple]
        exact congrArg (fun f : Equiv.Perm (Fin 4) => f x) hinv'
      rcases hbad with (((h | h) | h) | h) | (((h | h) | h) | h)
      · exact h1 0 h
      · exact h1 1 h
      · exact h1 2 h
      · exact h1 3 h
      · exact h (h2 0)
      · exact h (h2 1)
      · exact h (h2 2)
      · exact h (h2 3)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h
    · have hlt := hlt_use _ class_id h
      exact ⟨by omega, ⟨fun he => by omega, fun hf => absurd ⟨hf.2.2.1, hf.2.2.2⟩ (hnot_fpf _ (by simp) h)⟩⟩
    · have hlt := hlt_use _ class_trans h
      exact ⟨by omega, ⟨fun he => by omega, fun hf => absurd ⟨hf.2.2.1, hf.2.2.2⟩ (hnot_fpf _ (by simp) h)⟩⟩
    · have ha := List.all_eq_true.mp class_dtrans (permToTuple L2') h2m
      have hb := List.all_eq_true.mp ha (permToTuple L3') h3m
      rw [h]
      by_cases heq2 : permToTuple L2' = (0, 1, 2, 3) ∧ permToTuple L3' = (1, 0, 3, 2)
      · have h124 : count54 (1, 0, 3, 2) (permToTuple L2') (permToTuple L3') = 124 := by
          rw [heq2.1, heq2.2]; simpa [heq2.1, heq2.2] using hb
        have hL2_1 : L2 = 1 := by
          have hL2' : L2' = 1 := perm_eq_of_tuple_eq (by rw [heq2.1]; rfl)
          ext x; have := congrArg (fun f : Equiv.Perm (Fin 4) => f (g x)) hL2'
          simpa [L2', Equiv.Perm.mul_apply] using congrArg (fun y => (g⁻¹ y).val) this
        have hL3_L1 : L3 = L1 := by
          have hL3' : L3' = L1' := perm_eq_of_tuple_eq (by rw [heq2.2, h])
          ext x; have := congrArg (fun f : Equiv.Perm (Fin 4) => f (g x)) hL3'
          simpa [L3', L1', Equiv.Perm.mul_apply] using congrArg (fun y => (g⁻¹ y).val) this
        have hder_inv : (∀ x, L1' x ≠ x) ∧ L1' * L1' = 1 := by
          have hrep : (∀ x : Fin 4, appP (1, 0, 3, 2) x ≠ x) ∧
              (∀ x : Fin 4, appP (1, 0, 3, 2) (appP (1, 0, 3, 2) x) = x) := by decide
          refine ⟨fun x => by rw [← appP_permToTuple, h]; exact hrep.1 x, ?_⟩
          ext x; change (L1' (L1' x)).val = x.val
          rw [← appP_permToTuple, ← appP_permToTuple, h]; exact congrArg Fin.val (hrep.2 x)
        have hder : ∀ x, L1 x ≠ x := fun x hx =>
          hder_inv.1 (g x) (by simp [L1', Equiv.Perm.mul_apply, hx])
        have hinv : L1 * L1 = 1 := by
          ext x; have := congrArg (fun f : Equiv.Perm (Fin 4) => f (g x)) hder_inv.2
          simpa [L1', Equiv.Perm.mul_apply] using congrArg (fun y => (g⁻¹ y).val) this
        exact ⟨by omega, ⟨fun _ => ⟨hL2_1, hL3_L1, hder, hinv⟩, fun _ => h124⟩⟩
      · have hlt : count54 (1, 0, 3, 2) (permToTuple L2') (permToTuple L3') < 124 := by
          have hbool : (permToTuple L2' == (0, 1, 2, 3) && permToTuple L3' == (1, 0, 3, 2)) = false := by
            rw [Bool.and_eq_false_iff]; by_cases h2 : permToTuple L2' = (0, 1, 2, 3)
            · right; exact beq_eq_false_iff_ne.mpr (fun h3 => heq2 ⟨h2, h3⟩)
            · left; exact beq_eq_false_iff_ne.mpr h2
          simp [hbool] at hb; exact hb
        refine ⟨by omega, ⟨fun he => by omega, fun ⟨hL2_1, hL3_L1, _, _⟩ => absurd ?_ heq2⟩⟩
        constructor
        · have : L2' = 1 := by simp [L2', hL2_1]
          rw [this]; rfl
        · have : L3' = L1' := by simp [L3', L1', hL3_L1]
          rw [this, h]
    · have hlt := hlt_use _ class_3cyc h
      exact ⟨by omega, ⟨fun he => by omega, fun hf => absurd ⟨hf.2.2.1, hf.2.2.2⟩ (hnot_fpf _ (by simp) h)⟩⟩
    · have hlt := hlt_use _ class_4cyc h
      exact ⟨by omega, ⟨fun he => by omega, fun hf => absurd ⟨hf.2.2.1, hf.2.2.2⟩ (hnot_fpf _ (by simp) h)⟩⟩
  have hcount3 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      (perm5_4_words p.1 p.2.1 p.2.2).card = 124)).card = 3 := by
    have hbij : (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
        (perm5_4_words p.1 p.2.1 p.2.2).card = 124)).card
        = (allPerms4.filter (fun t =>
            (decide (∀ x : Fin 4, appP t x ≠ x)) &&
            (decide (∀ x : Fin 4, appP t (appP t x) = x)))).length := by
      have hfilt_eq : Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
            (perm5_4_words p.1 p.2.1 p.2.2).card = 124)
          = (Finset.univ.filter (fun L1 : Equiv.Perm (Fin 4) =>
              (∀ x, L1 x ≠ x) ∧ L1 * L1 = 1)).image (fun L1 => (L1, 1, L1)) := by
        ext ⟨L1, L2, L3⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hmain L1 L2 L3).2,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨h2, h3, hder, hinv⟩; exact ⟨L1, ⟨hder, hinv⟩, rfl, h2.symm, h3.symm⟩
        · rintro ⟨L, ⟨hder, hinv⟩, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hder, hinv⟩
      rw [hfilt_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun p => p.1) h)]
      have hnod_f : (allPerms4.filter (fun t =>
            (decide (∀ x : Fin 4, appP t x ≠ x)) &&
            (decide (∀ x : Fin 4, appP t (appP t x) = x)))).Nodup :=
        (by decide : allPerms4.Nodup).filter _
      rw [← List.toFinset_card_of_nodup hnod_f]
      refine Finset.card_bij (fun L1 _ => permToTuple L1) ?_ ?_ ?_
      · intro L1 hL1
        have hf := (Finset.mem_filter.mp hL1).2
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨permToTuple_mem_allPerms4 L1, fun x => ?_, fun x => ?_⟩
        · rw [appP_permToTuple]; exact hf.1 x
        · rw [appP_permToTuple, appP_permToTuple]
          exact congrArg (fun f : Equiv.Perm (Fin 4) => f x) hf.2
      · intro L1 _ L2 _ h; exact perm_eq_of_tuple_eq h
      · intro t ht
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
        have hnod_b : allPerms4.all (fun p =>
            (appP p 0 != appP p 1) && (appP p 0 != appP p 2) && (appP p 0 != appP p 3) &&
            (appP p 1 != appP p 2) && (appP p 1 != appP p 3) && (appP p 2 != appP p 3)) = true := by decide
        have hnod_t : appP t 0 ≠ appP t 1 ∧ appP t 0 ≠ appP t 2 ∧ appP t 0 ≠ appP t 3 ∧
            appP t 1 ≠ appP t 2 ∧ appP t 1 ≠ appP t 3 ∧ appP t 2 ≠ appP t 3 := by
          simpa [Bool.and_eq_true, bne_iff_ne, and_assoc] using List.all_eq_true.mp hnod_b t ht.1
        have ⟨h01, h02, h03, h12, h13, h23⟩ := hnod_t
        have hinj : Function.Injective (appP t) := by
          intro x y h
          fin_cases x <;> fin_cases y
          · rfl
          · exact absurd h h01
          · exact absurd h h02
          · exact absurd h h03
          · exact absurd h.symm h01
          · rfl
          · exact absurd h h12
          · exact absurd h h13
          · exact absurd h.symm h02
          · exact absurd h.symm h12
          · rfl
          · exact absurd h h23
          · exact absurd h.symm h03
          · exact absurd h.symm h13
          · exact absurd h.symm h23
          · rfl
        let L1 : Equiv.Perm (Fin 4) := Equiv.ofBijective (appP t) (Finite.injective_iff_bijective.mp hinj)
        refine ⟨L1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ht.2.1 x, ?_⟩, ?_⟩
        · ext x; exact congrArg Fin.val (ht.2.2 x)
        · cases t with | mk a r => cases r with | mk b r => cases r with | mk c d => rfl
    rw [hbij]; decide
  exact ⟨hPj, fun L1 L2 L3 => (hmain L1 L2 L3).1, fun L1 L2 L3 => (hmain L1 L2 L3).2, hcount3⟩

end UniformTuran
