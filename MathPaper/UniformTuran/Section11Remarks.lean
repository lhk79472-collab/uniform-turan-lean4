import MathPaper.UniformTuran.Statements
import MathPaper.UniformTuran.Weighted
import MathPaper.UniformTuran.Polynomials
import MathPaper.UniformTuran.Construction
import MathPaper.UniformTuran.EvenLowerBound
import MathPaper.UniformTuran.AlgebraicDegree
import MathPaper.UniformTuran.DualDP

/-!
# Section 11 (`sec:questions`): `q = 3` lower bound and open questions

Formalizes:
- The `q = 3` involution-weighted label palette `q3InvolutionPalette k`
  using `p = Equiv.swap (0 : Fin 3) 1` and weights `(y, y, 1 - 2y)`.
- Its admissibility for `S_F^(k)` whenever `F` is not 3-colorable (in particular
  `qOf F = 3`).
- Its exact weighted density `2 (y^k + k (1 - 2y) y^(k-1)) = 2 y^(k-1) (k - (2k - 1) y)`.
- The lower bound `2 ((k - 1) / (2k - 1))^(k - 1) ≤ π_u^(k-2)(S_F^(k))` for `qOf F = 3`.
- The `k = 4` comparison `54 / 343 > 4 / 27`.
- The two open question statements at the end of Section 11 (as `Prop` definitions,
  with zero `sorry` and zero `axiom`).
-/

namespace UniformTuran

open Finset

/-- The transposition swapping `0` and `1` and fixing `2` in `Fin 3`. -/
def swap01 : Fin 3 → Fin 3 := Equiv.swap (0 : Fin 3) 1

lemma swap01_involutive : Function.Involutive swap01 :=
  fun x => Equiv.swap_apply_self (0 : Fin 3) 1 x

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma swap01_eq_two_iff (x : Fin 3) : swap01 x = 2 ↔ x = 2 := by
  fin_cases x <;> decide

lemma swap01_iterate (n : ℕ) (x : Fin 3) :
    swap01^[n] x = if Even n then x else swap01 x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hE : Even m
    · have hO : ¬ Even (m + 1) := by intro h; exact (Nat.even_add_one.mp h) hE
      simp [hE, hO]
    · have hE' : Even (m + 1) := Nat.even_add_one.mpr hE
      simp [hE, hE', swap01_involutive x]

/-- The `q = 3` involution label palette with `λ_s = swap01^[s]`. -/
def q3InvolutionPalette (k : ℕ) : Palette k (Fin 3) :=
  labelPalette k 3 (fun s => swap01^[s])

/-- Admissibility of `q3InvolutionPalette k` for `S_F^(k)` when `qOf F = 3`. -/
theorem q3InvolutionPalette_admissible {k : ℕ} (hk : 4 ≤ k)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable 3) :
    Admissible (q3InvolutionPalette k) (suspension F k) :=
  labelPalette_admissible hk (fun s => swap01^[s]) F hcolor

/-- Substitution characterizing allowed words of `q3InvolutionPalette k`. -/
lemma mem_q3Involution_iff_subst {k : ℕ} (w : Fin k → Fin 3) :
    let u : Fin k → Fin 3 := fun i => swap01^[i.val] (w i)
    w ∈ (q3InvolutionPalette k).allowed ↔
      ((∀ i, u i ≠ 1) ∨ (∀ i, u i ≠ 0)) ∧
      (Finset.univ.filter (fun i : Fin k => u i = 2)).card ≤ 1 := by
  intro u
  have hbad : ∀ i j : Fin k, i < j →
      (swap01^[j.val - 1] (w i) ≠ swap01^[i.val] (w j) ↔ u i ≠ swap01 (u j)) := by
    intro i j hij
    have hi : w i = swap01^[i.val] (u i) := by
      dsimp [u]; rw [← Function.iterate_add_apply,
        show i.val + i.val = 2 * i.val by omega, swap01_iterate]
      simp
    have hj : w j = swap01^[j.val] (u j) := by
      dsimp [u]; rw [← Function.iterate_add_apply,
        show j.val + j.val = 2 * j.val by omega, swap01_iterate]
      simp
    have hL : swap01^[(j.val - 1) + i.val] (u i) = swap01^[i.val + j.val] (swap01 (u i)) := by
      rw [← Function.iterate_succ_apply, show (i.val + j.val).succ = i.val + j.val + 1 by omega]
      rw [swap01_iterate, swap01_iterate]
      have hpar : Even (j.val - 1 + i.val) ↔ Even (i.val + j.val + 1) := by
        have : j.val - 1 + i.val + 2 = i.val + j.val + 1 := by
          have : 1 ≤ j.val := by have := Fin.lt_def.mp hij; omega
          omega
        rw [← this]; simp [Nat.even_add]
      simp [hpar]
    rw [hi, hj]
    simp only [← Function.iterate_add_apply]
    rw [hL]
    have hinj : Function.Injective (swap01^[i.val + j.val]) := swap01_involutive.injective.iterate _
    constructor
    · intro hne heq; apply hne
      have : swap01 (u i) = u j := by rw [heq, swap01_involutive]
      exact congrArg (swap01^[i.val + j.val]) this
    · intro hne heq; apply hne
      have h1 := hinj heq
      rw [← h1, swap01_involutive]
  change w ∈ labelAllowed k 3 (fun s => swap01^[s]) ↔ _
  rw [mem_labelAllowed]
  have hcond : (∀ i j : Fin k, i < j → swap01^[j.val - 1] (w i) ≠ swap01^[i.val] (w j)) ↔
      (∀ i j : Fin k, i ≠ j → u i ≠ swap01 (u j)) := by
    constructor
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hbad i j hlt).mp (h i j hlt)
      · intro heq
        exact ((hbad j i hgt).mp (h j i hgt)) (by rw [heq, swap01_involutive])
    · intro h i j hij
      exact (hbad i j hij).mpr (h i j (ne_of_lt hij))
  rw [hcond]
  constructor
  · intro hall
    constructor
    · by_contra hboth; push_neg at hboth
      obtain ⟨⟨i, hi1⟩, ⟨j, hj0⟩⟩ := hboth
      have hij : i ≠ j := fun h => by subst h; rw [hi1] at hj0; exact absurd hj0 (by decide)
      exact hall i j hij (by rw [hi1, hj0]; decide)
    · by_contra hgt1
      have h1 : 1 < (Finset.univ.filter (fun i : Fin k => u i = 2)).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1
      have hi2 := (Finset.mem_filter.mp hi).2
      have hj2 := (Finset.mem_filter.mp hj).2
      exact hall i j hij (by rw [hi2, hj2]; decide)
  · rintro ⟨h01, h2⟩ i j hij heq
    have hcase : (u i = 0 ∧ u j = 1) ∨ (u i = 1 ∧ u j = 0) ∨ (u i = 2 ∧ u j = 2) := by
      rcases fin3_cases (u i) with h0 | h0 | h0 <;> rcases fin3_cases (u j) with h1 | h1 | h1 <;>
        simp [h0, h1, swap01] at heq ⊢
      · exfalso; exact absurd heq (by decide)
      · exfalso; exact absurd heq (by decide)
    rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases h01 with h1 | h0
      · exact h1 j hj
      · exact h0 i hi
    · rcases h01 with h1 | h0
      · exact h1 i hi
      · exact h0 j hj
    · have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter (fun t => u t = 2) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at this; omega

/-- Exact weighted density of `q3InvolutionPalette k` for weight `(y, y, 1 - 2y)`. -/
theorem q3InvolutionPalette_weightedDensity {k : ℕ} (hk : 2 ≤ k) (y : ℝ) :
    let μ : Fin 3 → ℝ := ![y, y, 1 - 2 * y]
    weightedDensity μ (q3InvolutionPalette k)
      = 2 * (y ^ k + (k : ℝ) * (1 - 2 * y) * y ^ (k - 1)) := by
  intro μ
  let σ : (Fin k → Fin 3) ≃ (Fin k → Fin 3) :=
    { toFun := fun w i => swap01^[i.val] (w i)
      invFun := fun u i => swap01^[i.val] (u i)
      left_inv := fun w => funext fun i => by
        dsimp only
        rw [← Function.iterate_add_apply, show i.val + i.val = 2 * i.val by omega, swap01_iterate]
        simp
      right_inv := fun u => funext fun i => by
        dsimp only
        rw [← Function.iterate_add_apply, show i.val + i.val = 2 * i.val by omega, swap01_iterate]
        simp }
  have hμ_inv : ∀ x : Fin 3, μ (swap01 x) = μ x := by
    intro x; fin_cases x <;> simp [μ, swap01] <;> rfl
  have hμ_it : ∀ n (x : Fin 3), μ (swap01^[n] x) = μ x := fun n x => by
    rw [swap01_iterate]; split_ifs <;> simp [hμ_inv]
  let A0 : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun u => (∀ i, u i ≠ 1) ∧ (Finset.univ.filter (fun i => u i = 2)).card ≤ 1)
  let A1 : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun u => (∀ i, u i ≠ 0) ∧ (Finset.univ.filter (fun i => u i = 2)).card ≤ 1)
  have hwd_A0 : ∑ u ∈ A0, wordWeight μ u = y ^ k + (k : ℝ) * (1 - 2 * y) * y ^ (k - 1) := by
    let B0 : Finset (Fin k → Fin 3) := {fun _ => 0}
    let B1 : Finset (Fin k → Fin 3) :=
      (Finset.univ : Finset (Fin k)).image (fun i0 => fun i => if i = i0 then 2 else 0)
    have hA0_eq : A0 = B0 ∪ B1 := by
      ext u; simp only [A0, B0, B1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨hne1, hc⟩
        by_cases hc0 : (Finset.univ.filter (fun i : Fin k => u i = 2)).card = 0
        · left; ext i
          have hne2 : u i ≠ 2 := fun h => by
            have hmem : i ∈ Finset.univ.filter (fun t : Fin k => u t = 2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
          have h1 := hne1 i
          rcases fin3_cases (u i) with h | h | h <;> simp_all
        · right
          have hc1 : (Finset.univ.filter (fun i : Fin k => u i = 2)).card = 1 := by omega
          obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc1
          refine ⟨i0, ?_⟩; ext i
          by_cases hii : i = i0
          · subst hii; have : i ∈ Finset.univ.filter (fun t => u t = 2) := by rw [hi0]; simp
            simp [(Finset.mem_filter.mp this).2]
          · have hne2 : u i ≠ 2 := fun h => by
              have : i ∈ Finset.univ.filter (fun t => u t = 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hi0, Finset.mem_singleton] at this; exact hii this
            have h1 := hne1 i; simp only [hii, ↓reduceIte]
            rcases fin3_cases (u i) with h | h | h <;> simp_all
      · rintro (rfl | ⟨i0, rfl⟩)
        · exact ⟨fun _ => Fin.zero_ne_one, by simp⟩
        · refine ⟨fun i => by dsimp only; split_ifs <;> decide, ?_⟩
          have hEq : Finset.univ.filter (fun i : Fin k => (if i = i0 then (2 : Fin 3) else 0) = 2) = {i0} := by
            ext i; simp
          rw [hEq, Finset.card_singleton]
    have hdisjB : Disjoint B0 B1 := by
      refine Finset.disjoint_left.mpr fun u h0 h1 => ?_
      rw [Finset.mem_singleton] at h0; obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp h1
      have := congrFun h0 i0; simp at this
    rw [hA0_eq, Finset.sum_union hdisjB]
    have hs0 : ∑ u ∈ B0, wordWeight μ u = y ^ k := by
      simp [B0, wordWeight, μ]
    have hs1 : ∑ u ∈ B1, wordWeight μ u = (k : ℝ) * (1 - 2 * y) * y ^ (k - 1) := by
      rw [Finset.sum_image]
      · have hpt : ∀ i0 : Fin k, wordWeight μ (fun i => if i = i0 then 2 else 0)
            = (1 - 2 * y) * y ^ (k - 1) := by
          intro i0; unfold wordWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte, μ, Matrix.cons_val_two, Matrix.cons_val_zero]
          congr 1
          have hrest : ∀ i ∈ Finset.univ.erase i0,
              (![y, y, 1 - 2 * y] : Fin 3 → ℝ) (if i = i0 then 2 else 0) = y := fun i hi => by
            simp [(Finset.mem_erase.mp hi).1]
          rw [Finset.prod_congr rfl hrest, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        simp_rw [hpt, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
      · intro i1 _ i2 _ hEq
        have := congrFun hEq i1; by_contra hne; simp [hne] at this
    rw [hs0, hs1]
  have hwd_A1 : ∑ u ∈ A1, wordWeight μ u = ∑ u ∈ A0, wordWeight μ u := by
    refine Finset.sum_bij (fun u _ i => swap01 (u i)) ?_ ?_ ?_ ?_
    · intro u hu; have hf := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_, ?_⟩
      · intro h1; exact hf.2.1 i (by have := congrArg swap01 h1; rwa [swap01_involutive] at this)
      · have hEq : Finset.univ.filter (fun i => swap01 (u i) = 2) =
            Finset.univ.filter (fun i => u i = 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap01_eq_two_iff]
        rw [hEq]; exact hf.2.2
    · intro u1 _ u2 _ hEq; ext i
      exact congrArg Fin.val (swap01_involutive.injective (congrFun hEq i))
    · intro v hv; have hf := Finset.mem_filter.mp hv
      refine ⟨fun i => swap01 (v i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_, ?_⟩,
        funext fun i => swap01_involutive (v i)⟩
      · intro h0; exact hf.2.1 i (by have := congrArg swap01 h0; rwa [swap01_involutive] at this)
      · have hEq : Finset.univ.filter (fun i => swap01 (v i) = 2) =
            Finset.univ.filter (fun i => v i = 2) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap01_eq_two_iff]
        rw [hEq]; exact hf.2.2
    · intro u _; unfold wordWeight; apply Finset.prod_congr rfl; intro i _; exact (hμ_inv (u i)).symm
  have hdisjA : Disjoint A0 A1 := by
    refine Finset.disjoint_left.mpr fun u h0 h1 => ?_
    have hf0 := Finset.mem_filter.mp h0
    have hf1 := Finset.mem_filter.mp h1
    have hall2 : ∀ i : Fin k, u i = 2 := fun i => by
      have hne1 := hf0.2.1 i; have hne0 := hf1.2.1 i
      rcases fin3_cases (u i) with h | h | h <;> simp_all
    have hfilt : Finset.univ.filter (fun i : Fin k => u i = 2) = Finset.univ := by
      ext i; simp [hall2 i]
    have hc := hf0.2.2; rw [hfilt, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hwd_eq : weightedDensity μ (q3InvolutionPalette k) = ∑ u ∈ A0 ∪ A1, wordWeight μ u := by
    unfold weightedDensity
    refine Finset.sum_bij (fun w _ => σ w) ?_ ?_ ?_ ?_
    · intro w hw
      have hmem := (mem_q3Involution_iff_subst w).mp hw
      dsimp only at hmem
      simp only [Finset.mem_union, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hmem.1 with h1 | h0
      · exact Or.inl ⟨h1, hmem.2⟩
      · exact Or.inr ⟨h0, hmem.2⟩
    · intro w1 _ w2 _ h; exact σ.injective h
    · intro u hu
      refine ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩
      apply (mem_q3Involution_iff_subst (σ.symm u)).mpr
      have hsu : ∀ i : Fin k, swap01^[i.val] (σ.symm u i) = u i := fun i =>
        congrFun (by simpa [σ] using σ.apply_symm_apply u) i
      change ((∀ i, swap01^[i.val] (σ.symm u i) ≠ 1) ∨
          (∀ i, swap01^[i.val] (σ.symm u i) ≠ 0)) ∧
        (Finset.univ.filter (fun i : Fin k => swap01^[i.val] (σ.symm u i) = 2)).card ≤ 1
      have hfilt : Finset.univ.filter (fun i : Fin k => swap01^[i.val] (σ.symm u i) = 2) =
          Finset.univ.filter (fun i : Fin k => u i = 2) := by
        ext i; simp [hsu]
      rw [hfilt]
      simp_rw [hsu]
      simp only [Finset.mem_union, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨h1, hc⟩ | ⟨h0, hc⟩
      · exact ⟨Or.inl h1, hc⟩
      · exact ⟨Or.inr h0, hc⟩
    · intro w _; unfold wordWeight
      apply Finset.prod_congr rfl; intro i _; exact (hμ_it i.val (w i)).symm
  rw [hwd_eq, Finset.sum_union hdisjA, hwd_A1, hwd_A0]; ring

/-- Factored form of the weighted density: `2 y^(k-1) (k - (2k - 1) y)`. -/
lemma q3Involution_density_factored {k : ℕ} (hk : 2 ≤ k) (y : ℝ) :
    2 * (y ^ k + (k : ℝ) * (1 - 2 * y) * y ^ (k - 1))
      = 2 * y ^ (k - 1) * ((k : ℝ) - (2 * (k : ℝ) - 1) * y) := by
  have hy : y ^ k = y ^ (k - 1) * y := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hy]; ring

/-- **Section 11 (`q = 3` lower bound)**:
For every `k ≥ 4` and finite simple graph `F` with at least one edge and `qOf F = 3`,
`2 ((k - 1) / (2k - 1))^(k - 1) ≤ π_u^(k-2)(S_F^(k))`. -/
theorem sec11_q3_lower_bound {k : ℕ} (hk : 4 ≤ k)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hF : ∃ u v, F.Adj u v) (hq : qOf F = 3) :
    2 * (((k : ℝ) - 1) / (2 * (k : ℝ) - 1)) ^ (k - 1)
      ≤ uniformTuránDensity k (suspension F k) := by
  set y : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ) - 1)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hden.le
  have hy_half : y ≤ 1 / 2 := by
    dsimp [y]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
  let μ : Fin 3 → ℝ := ![y, y, 1 - 2 * y]
  have hμ_nn : ∀ x, 0 ≤ μ x := by
    intro x; fin_cases x <;> simp [μ] <;> linarith
  have hμ_sum : ∑ x, μ x = 1 := by
    simp [Fin.sum_univ_three, μ]; ring
  have hcolor : ¬ F.Colorable 3 := not_colorable_of_qOf_eq F (by omega) hq
  have hlb := thm_palette_weighted hk (suspension F k) (suspension_isKUniform F k (by omega))
    (q3InvolutionPalette k) μ hμ_nn hμ_sum (q3InvolutionPalette_admissible hk F hcolor)
  have hval : weightedDensity μ (q3InvolutionPalette k)
      = 2 * (((k : ℝ) - 1) / (2 * (k : ℝ) - 1)) ^ (k - 1) := by
    rw [q3InvolutionPalette_weightedDensity (by omega) y, q3Involution_density_factored (by omega) y]
    have hfac : (k : ℝ) - (2 * (k : ℝ) - 1) * y = 1 := by
      dsimp [y]; rw [mul_div_cancel₀ _ hden.ne']; ring
    rw [hfac, mul_one]
  exact hval ▸ hlb

/-- **Section 11 (`k = 4, q = 3` numerical comparison)**:
The `q = 3` involution construction gives `54 / 343`, strictly beating the uniform
three-cycle count `G(1) = 4 / 27`. -/
theorem sec11_q3_k4_comparison :
    2 * (((4 : ℝ) - 1) / (2 * (4 : ℝ) - 1)) ^ (4 - 1) = 54 / 343 ∧
    Gk 4 3 1 = 4 / 27 ∧
    (4 / 27 : ℝ) < 54 / 343 := by
  have hs0 : Nat.stirlingSecond 0 0 = 1 := by decide
  have hs10 : Nat.stirlingSecond 1 0 = 0 := by decide
  have hs11 : Nat.stirlingSecond 1 1 = 1 := by decide
  have hs20 : Nat.stirlingSecond 2 0 = 0 := by decide
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  have hs30 : Nat.stirlingSecond 3 0 = 0 := by decide
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs33 : Nat.stirlingSecond 3 3 = 1 := by decide
  have hs40 : Nat.stirlingSecond 4 0 = 0 := by decide
  have hs41 : Nat.stirlingSecond 4 1 = 1 := by decide
  have hs42 : Nat.stirlingSecond 4 2 = 7 := by decide
  have hs43 : Nat.stirlingSecond 4 3 = 6 := by decide
  have hs44 : Nat.stirlingSecond 4 4 = 1 := by decide
  have hG : Gk 4 3 1 = 4 / 27 := by
    unfold Gk Wk Pj exWeight
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, hs0, hs10, hs11, hs20, hs21, hs22, hs30, hs31, hs32, hs33,
      hs40, hs41, hs42, hs43, hs44]
    norm_num [Nat.choose]
  exact ⟨by norm_num, hG, by norm_num⟩

/-- **Section 11, Open Question 1**: Does the algebraic degree bound `k - 1` occur
for infinitely many odd `q` in every fixed uniformity `k ≥ 4`? -/
def OpenQuestion_DegreeBoundAttainedInfinitelyOften : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ Odd q ∧
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (F : SimpleGraph β),
      (∃ u v, F.Adj u v) ∧ qOf F = q ∧
      IsIntegral ℚ (uniformTuránDensity k (suspension F k)) ∧
      (minpoly ℚ (uniformTuránDensity k (suspension F k))).natDegree = k - 1

/-- **Section 11, Open Question 2** (`[MS, Question 4]`): Can the matching-cover
argument be made sharp for every even `q ≥ 2` and `k ≥ 4`? -/
def OpenQuestion_MatchingCoverSharpAllEven : Prop :=
  ∀ k q : ℕ, 4 ≤ k → Even q → 2 ≤ q →
    (dualDPColorFunction k q : ℝ) = Pj k (q : ℝ)

end UniformTuran
