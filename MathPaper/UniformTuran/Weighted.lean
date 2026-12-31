import MathPaper.UniformTuran.PaletteTheorem
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic

/-!
# Weighted palette density

The paper evaluates constructions with a probability distribution `μ` on the
colour set: the quantity maximised in the palette theorem can equivalently be
taken over `μ^{⊗k}(A)`.  This file records that weighted density, proves it
specialises to the unweighted one for the uniform law, and proves the weighted
form of the palette theorem (`thm_palette_weighted`) from `thm_palette` by the
cloning and rational-approximation argument described in Section 2 of the paper.
-/

namespace UniformTuran

open Finset

/-- The weight of a word under the probability law `μ`. -/
noncomputable def wordWeight {γ : Type*} {k : ℕ} (μ : γ → ℝ) (c : Fin k → γ) : ℝ :=
  ∏ i, μ (c i)

/-- The weighted density `μ^{⊗k}(A)` of a palette. -/
noncomputable def weightedDensity {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (P : Palette k γ) : ℝ :=
  ∑ c ∈ P.allowed, wordWeight μ c


/-- For the uniform law on a palette with `q` colours, the weighted density is
the unweighted palette density. -/
lemma weightedDensity_uniform {k q : ℕ} (P : Palette k (Fin q)) :
    weightedDensity (fun _ => ((q : ℝ))⁻¹) P = P.density := by
  classical
  have hterm : ∀ c ∈ P.allowed, wordWeight (fun _ : Fin q => ((q : ℝ))⁻¹) c
      = ((q : ℝ))⁻¹ ^ k := by
    intro c _
    simp [wordWeight]
  rw [weightedDensity, Finset.sum_congr rfl hterm, Finset.sum_const]
  simp only [nsmul_eq_mul]
  unfold Palette.density
  simp only [Fintype.card_fin]
  rw [inv_pow, div_eq_mul_inv]

/-- Lipschitz estimate for a finite product of numbers in `[0, 1]`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have hbi := hb i (Finset.mem_insert_self i s)
    have hdi := hd i (Finset.mem_insert_self i s)
    have hpa0 : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj => (ha j (Finset.mem_insert_of_mem hj)).1
    have hpa1 : ∏ j ∈ s, a j ≤ 1 := by
      have : ∀ t : Finset ι, (∀ j ∈ t, 0 ≤ a j ∧ a j ≤ 1) → ∏ j ∈ t, a j ≤ 1 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert x t hx iht =>
          rw [Finset.prod_insert hx]
          have hx' := ht x (Finset.mem_insert_self x t)
          have hpt := iht fun j hj => ht j (Finset.mem_insert_of_mem hj)
          have hpt0 : 0 ≤ ∏ j ∈ t, a j :=
            Finset.prod_nonneg fun j hj => (ht j (Finset.mem_insert_of_mem hj)).1
          calc a x * ∏ j ∈ t, a j ≤ 1 * 1 := mul_le_mul hx'.2 hpt hpt0 zero_le_one
            _ = 1 := one_mul 1
      exact this s fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hrec := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        = |(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by ring_nf
      _ ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := abs_add_le _ _
      _ = |a i - b i| * ∏ j ∈ s, a j + b i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpa0, abs_of_nonneg hbi.1]
      _ ≤ δ * 1 + 1 * ((s.card : ℝ) * δ) :=
          add_le_add (mul_le_mul hdi hpa1 hpa0 hδ)
            (mul_le_mul hbi.2 hrec (abs_nonneg _) zero_le_one)
      _ = ((s.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Lipschitz estimate for `weightedDensity` under the `ℓ^∞` distance on `[0, 1]^γ`. -/
private lemma abs_weightedDensity_sub_le {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) {μ ν : γ → ℝ}
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (hν : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x, |μ x - ν x| ≤ δ) :
    |weightedDensity μ P - weightedDensity ν P| ≤ (P.allowed.card : ℝ) * (k : ℝ) * δ := by
  unfold weightedDensity
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c ∈ P.allowed, |wordWeight μ c - wordWeight ν c|
      ≤ ∑ _c ∈ P.allowed, (k : ℝ) * δ := by
        apply Finset.sum_le_sum
        intro c _
        unfold wordWeight
        have h := abs_prod_sub_prod_le Finset.univ (fun i : Fin k => μ (c i))
          (fun i : Fin k => ν (c i))
          (fun i _ => hμ (c i)) (fun i _ => hν (c i)) hδ (fun i _ => hd (c i))
        simpa [Finset.card_univ, Fintype.card_fin] using h
    _ = (P.allowed.card : ℝ) * (k : ℝ) * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Cloning lemma: for any integer clone multiplicities `m : γ → ℕ` with total
`N = ∑ x, m x ≥ 1`, the rational-weight density is bounded by `uniformTuránDensity`. -/
private lemma weightedDensity_clone_le_uniformTuránDensity {k : ℕ} (hk : 3 ≤ k)
    {α : Type*} [Fintype α] [DecidableEq α] (H : Hypergraph α) (hH : IsKUniform H k)
    {γ : Type*} [Fintype γ] [DecidableEq γ] (P : Palette k γ) (hadm : Admissible P H)
    (m : γ → ℕ) (hN : 1 ≤ ∑ x : γ, m x) :
    let N : ℕ := ∑ x : γ, m x
    weightedDensity (fun x => (m x : ℝ) / (N : ℝ)) P ≤ uniformTuránDensity k H := by
  classical
  intro N
  let Clone : Type _ := Σ x : γ, Fin (m x)
  have hcard : Fintype.card Clone = N := by
    simp [Clone, N, Fintype.card_sigma, Fintype.card_fin]
  let e : Fin N ≃ Clone := (Fintype.equivFinOfCardEq hcard).symm
  let π : Fin N → γ := fun z => (e z).1
  let Pclone : Palette k (Fin N) :=
    ⟨Finset.univ.filter (fun w : Fin k → Fin N => (fun i => π (w i)) ∈ P.allowed)⟩
  have hadm_clone : Admissible Pclone H := by
    rintro ⟨o, φ, hφ⟩
    apply hadm
    let : LinearOrder α := o
    refine ⟨o, fun f => π (φ f), ?_⟩
    intro ed hed hcard_ed
    have hmem := hφ ed hed hcard_ed
    simp only [Pclone, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hfiber_card : ∀ c : Fin k → γ,
      (Finset.univ.filter (fun w : Fin k → Fin N => (fun i => π (w i)) = c)).card
        = ∏ i : Fin k, m (c i) := by
    intro c
    let eqv : { w : Fin k → Fin N // (fun i => π (w i)) = c } ≃ (∀ i : Fin k, Fin (m (c i))) :=
      { toFun := fun w i => Fin.cast (congrArg m (congrFun w.2 i)) (e (w.1 i)).2
        invFun := fun g => ⟨fun i => e.symm ⟨c i, g i⟩, funext fun i => by simp [π]⟩
        left_inv := fun ⟨w, hw⟩ => Subtype.ext <| funext fun i => by
          apply e.injective
          rw [e.apply_symm_apply]
          have h1 : (e (w i)).1 = c i := congrFun hw i
          apply Sigma.ext h1.symm
          have hheq : ∀ (x y : γ) (h : x = y) (j : Fin (m x)),
              HEq (Fin.cast (congrArg m h) j) j := by
            rintro x _ rfl j; rfl
          exact hheq (e (w i)).1 (c i) h1 (e (w i)).2
        right_inv := fun g => funext fun i => by
          apply Fin.ext
          change (e (e.symm ⟨c i, g i⟩)).2.val = (g i).val
          rw [e.apply_symm_apply] }
    calc (Finset.univ.filter (fun w : Fin k → Fin N => (fun i => π (w i)) = c)).card
        = Fintype.card { w : Fin k → Fin N // (fun i => π (w i)) = c } := by
          rw [Fintype.card_subtype]
      _ = Fintype.card (∀ i : Fin k, Fin (m (c i))) := Fintype.card_congr eqv
      _ = ∏ i : Fin k, m (c i) := by simp [Fintype.card_pi, Fintype.card_fin]
  have hcard_clone : Pclone.allowed.card = ∑ c ∈ P.allowed, ∏ i : Fin k, m (c i) := by
    have hmap := Finset.card_eq_sum_card_fiberwise
      (f := fun w : Fin k → Fin N => fun i => π (w i))
      (s := Pclone.allowed) (t := P.allowed)
      (fun w hw => (Finset.mem_filter.mp hw).2)
    rw [hmap]
    apply Finset.sum_congr rfl
    intro c hc
    have hfilt : Pclone.allowed.filter (fun w => (fun i => π (w i)) = c)
        = Finset.univ.filter (fun w : Fin k → Fin N => (fun i => π (w i)) = c) := by
      ext w
      simp only [Pclone, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ hc, h⟩⟩
    rw [hfilt, hfiber_card c]
  have hdens_eq : weightedDensity (fun x => (m x : ℝ) / (N : ℝ)) P = Pclone.density := by
    unfold weightedDensity Palette.density
    rw [Fintype.card_fin, hcard_clone]
    rw [show ((∑ c ∈ P.allowed, ∏ i : Fin k, m (c i) : ℕ) : ℝ) =
        ∑ c ∈ P.allowed, ((∏ i : Fin k, m (c i) : ℕ) : ℝ) from Nat.cast_sum _ _]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    unfold wordWeight
    rw [← div_eq_mul_inv, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hdens_eq]
  exact palette_density_le_uniformTuránDensity hk hH hN Pclone hadm_clone

/-- **Weighted palette theorem** (the `μ^{⊗k}(A)` form used in Section 2.2).

Proved from `thm_palette` by replacing each colour by a set of clones of
proportional size and approximating real weights by rationals. -/
theorem thm_palette_weighted {k : ℕ} (hk : 4 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hypergraph α) (hH : IsKUniform H k)
    {γ : Type*} [Fintype γ] [DecidableEq γ] (P : Palette k γ) (μ : γ → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hadm : Admissible P H) :
    weightedDensity μ P ≤ uniformTuránDensity k H := by
  have hμ_le1 : ∀ x, μ x ≤ 1 := fun x =>
    (Finset.single_le_sum (fun y _ => hμ y) (Finset.mem_univ x)).trans_eq hμ1
  have hcardγ_pos : 0 < Fintype.card γ := by
    by_contra h0
    have hE : (Finset.univ : Finset γ) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ]; omega)
    rw [hE, Finset.sum_empty] at hμ1
    norm_num at hμ1
  apply le_of_forall_pos_le_add
  intro ε hε
  let L : ℝ := (P.allowed.card : ℝ) * (k : ℝ) * ((Fintype.card γ : ℝ) + 1)
  have hL_nn : 0 ≤ L := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (L / ε))
  have hM1R : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_eps : L / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  let m : γ → ℕ := fun x => Nat.floor ((M : ℝ) * μ x) + 1
  let N : ℕ := ∑ x : γ, m x
  have hm_ge : ∀ x, (M : ℝ) * μ x ≤ (m x : ℝ) := fun x => by
    have := Nat.lt_floor_add_one ((M : ℝ) * μ x)
    dsimp [m]; push_cast; linarith
  have hm_le : ∀ x, (m x : ℝ) ≤ (M : ℝ) * μ x + 1 := fun x => by
    have := Nat.floor_le (mul_nonneg hMpos.le (hμ x))
    dsimp [m]; push_cast; linarith
  have hN_ge : (M : ℝ) ≤ (N : ℝ) := by
    have hsum : (∑ x : γ, (M : ℝ) * μ x) ≤ ∑ x : γ, (m x : ℝ) :=
      Finset.sum_le_sum fun x _ => hm_ge x
    rw [← Finset.mul_sum, hμ1, mul_one] at hsum
    simpa [N, Nat.cast_sum] using hsum
  have hN_le : (N : ℝ) ≤ (M : ℝ) + (Fintype.card γ : ℝ) := by
    have hsum : (∑ x : γ, (m x : ℝ)) ≤ ∑ x : γ, ((M : ℝ) * μ x + 1) :=
      Finset.sum_le_sum fun x _ => hm_le x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    simpa [N, Nat.cast_sum] using hsum
  have hN_pos_nat : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  let ν : γ → ℝ := fun x => (m x : ℝ) / (N : ℝ)
  have hν_bd : ∀ x, 0 ≤ ν x ∧ ν x ≤ 1 := fun x => by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr ?_⟩
    have h1 : m x ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    exact_mod_cast h1
  let δ : ℝ := ((Fintype.card γ : ℝ) + 1) / (M : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hdist : ∀ x, |μ x - ν x| ≤ δ := fun x => by
    have hnum_eq : μ x - ν x = ((N : ℝ) * μ x - (m x : ℝ)) / (N : ℝ) := by
      dsimp [ν]; field_simp [hNpos.ne']
    have h1 : (M : ℝ) * μ x ≤ (N : ℝ) * μ x :=
      mul_le_mul_of_nonneg_right hN_ge (hμ x)
    have h2 : (N : ℝ) * μ x ≤ (M : ℝ) * μ x + (Fintype.card γ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hN_le (hμ x)
      have hcard_nn : 0 ≤ (Fintype.card γ : ℝ) := Nat.cast_nonneg _
      nlinarith [hμ_le1 x]
    have habs_num : |(N : ℝ) * μ x - (m x : ℝ)| ≤ (Fintype.card γ : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [hm_ge x, hm_le x]
    rw [hnum_eq, abs_div, abs_of_pos hNpos]
    calc |(N : ℝ) * μ x - (m x : ℝ)| / (N : ℝ)
        ≤ ((Fintype.card γ : ℝ) + 1) / (N : ℝ) := div_le_div_of_nonneg_right habs_num hNpos.le
      _ ≤ ((Fintype.card γ : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hMpos hN_ge
  have hlip := abs_weightedDensity_sub_le P (fun x => ⟨hμ x, hμ_le1 x⟩) hν_bd hδ0 hdist
  have hclone := weightedDensity_clone_le_uniformTuránDensity (by omega : 3 ≤ k) H hH P hadm m hN_pos_nat
  have herr : (P.allowed.card : ℝ) * (k : ℝ) * δ ≤ ε := by
    have hrew : (P.allowed.card : ℝ) * (k : ℝ) * δ = L / (M : ℝ) := by
      dsimp [L, δ]; ring
    rw [hrew, div_le_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hM_eps
    linarith
  have hsub : weightedDensity μ P - weightedDensity ν P ≤ ε :=
    (le_abs_self _).trans (hlip.trans herr)
  linarith

end UniformTuran