import MathPaper.UniformTuran.ForestConstantBounds
import MathPaper.UniformTuran.ConstantPos
import Mathlib.Data.Nat.Choose.Cast

/-!
# The explicit upper bound for `J_k(M)`

Isolates the rank-two term and bounds all higher ranks by `E_k C_* M`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000 in
lemma Jk_le {k : ℕ} (hk : 4 ≤ k) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    Jk k M ≤ ((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * M := by
  classical
  let A : ℝ := (Acoef k : ℝ)
  let f : ℕ → ℝ := fun r =>
    if 2 ≤ r then (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2) else 0
  have hJ : Jk k M = A⁻¹ * ∑ r ∈ Finset.range k, f r := by
    unfold Jk
    change ((Acoef k : ℝ))⁻¹ * ∑ r ∈ Finset.range k, f r = A⁻¹ * _
    rfl
  have hApos : 0 < A := by
    dsimp [A]
    exact_mod_cast Acoef_pos (by omega : 2 ≤ k)
  have hk0g : 0 ≤ (k : ℝ) - 1 := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hAne : A ≠ 0 := ne_of_gt hApos
  have h2mem : 2 ∈ Finset.range k := by
    rw [Finset.mem_range]
    omega
  have hsplit : (∑ r ∈ Finset.range k, f r)
      = f 2 + ∑ r ∈ (Finset.range k).erase 2, f r := by
    rw [Finset.add_sum_erase _ _ h2mem]
  have hf2 : f 2 = (nkr k 2 : ℝ) := by
    dsimp [f]
    norm_num [cr]
    ring
  have hchoose : (nkr k 2 : ℝ) = A * (A - 1) / 2 := by
    rw [card_bipartiteGraphs_two]
    have hreal : ((Nat.choose (Acoef k) 2 : ℕ) : ℝ) =
        (Acoef k : ℝ) * ((Acoef k : ℝ) - 1) / 2 := by
      rw [Nat.cast_choose_two]
    simpa [A] using hreal
  have hf2' : A⁻¹ * f 2 = (A - 1) / 2 := by
    rw [hf2, hchoose]
    field_simp [hAne]
  have hrest : (∑ r ∈ (Finset.range k).erase 2, f r)
      ≤ (∑ r ∈ (Finset.range k).erase 2, if 2 ≤ r then (nkr k r : ℝ) else 0)
          * (((k : ℝ) - 1) * Cstar k * M) := by
    have hterm : ∀ r ∈ (Finset.range k).erase 2,
        f r ≤ (if 2 ≤ r then (nkr k r : ℝ) else 0) *
          (((k : ℝ) - 1) * Cstar k * M) := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
      by_cases h2 : 2 ≤ r
      · have hr3 : 3 ≤ r := by
          have hne : r ≠ 2 := (Finset.mem_erase.mp hr).1
          omega
        have hrle : (r : ℝ) ≤ (k : ℝ) - 1 := by
          have hnat : r ≤ k - 1 := by omega
          have hcast : (r : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]
            norm_num
          rwa [hsub] at hcast
        have hcrle : cr r ≤ Cstar k := cr_le_Cstar h2 (by omega)
        have hpow : M ^ (r - 2) ≤ M := by
          have h := pow_le_pow_of_le_one hM0 hM1 (by omega : 1 ≤ r - 2)
          simpa using h
        have hn0 : 0 ≤ (nkr k r : ℝ) := nkr_nonneg k r
        have hcr0 : 0 ≤ cr r := cr_nonneg h2
        have hC0 : 0 ≤ Cstar k := Cstar_nonneg (by omega : 2 ≤ k)
        have hk0 : 0 ≤ (k : ℝ) - 1 := by
          have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h1 : (nkr k r : ℝ) * (r : ℝ) * cr r
            ≤ (nkr k r : ℝ) * ((k : ℝ) - 1) * Cstar k := by
          have hnr : (nkr k r : ℝ) * (r : ℝ)
              ≤ (nkr k r : ℝ) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hrle hn0
          have hmn : 0 ≤ (nkr k r : ℝ) * ((k : ℝ) - 1) :=
            mul_nonneg hn0 hk0
          exact mul_le_mul hnr hcrle hcr0 hmn
        have h2' : (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2)
            ≤ (nkr k r : ℝ) * ((k : ℝ) - 1) * Cstar k * M := by
          have hnn : 0 ≤ (nkr k r : ℝ) * ((k : ℝ) - 1) * Cstar k :=
            mul_nonneg (mul_nonneg hn0 hk0) hC0
          exact mul_le_mul h1 hpow (pow_nonneg hM0 _) hnn
        simp only [h2, if_true]
        simpa [f, h2, mul_assoc] using h2'
      · simp only [h2, if_false]
        simp [f, h2]
    calc
      (∑ r ∈ (Finset.range k).erase 2, f r)
          ≤ ∑ r ∈ (Finset.range k).erase 2,
              (if 2 ≤ r then (nkr k r : ℝ) else 0) *
                (((k : ℝ) - 1) * Cstar k * M) :=
            Finset.sum_le_sum hterm
      _ = (∑ r ∈ (Finset.range k).erase 2,
              if 2 ≤ r then (nkr k r : ℝ) else 0) *
            (((k : ℝ) - 1) * Cstar k * M) := by
            rw [Finset.sum_mul]
  have hsumle : (∑ r ∈ (Finset.range k).erase 2,
        if 2 ≤ r then (nkr k r : ℝ) else 0) ≤ Nk k := by
    have hsub : (Finset.range k).erase 2 ⊆ Finset.range k := Finset.erase_subset _ _
    have hle : (∑ r ∈ (Finset.range k).erase 2,
          if 2 ≤ r then (nkr k r : ℝ) else 0)
        ≤ ∑ r ∈ Finset.range k, if 2 ≤ r then (nkr k r : ℝ) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r hr hnot
      by_cases h2 : 2 ≤ r <;> simp [h2]
    have hle2 : (∑ r ∈ Finset.range k, if 2 ≤ r then (nkr k r : ℝ) else 0)
        ≤ ∑ r ∈ Finset.range k, (nkr k r : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases h2 : 2 ≤ r <;> simp [h2, nkr_nonneg]
    exact le_trans (le_trans hle hle2) (sum_nkr_range_lt_le_Nk (by omega))
  have hrest2 : (∑ r ∈ (Finset.range k).erase 2, f r)
      ≤ Nk k * (((k : ℝ) - 1) * Cstar k * M) := by
    exact le_trans hrest (mul_le_mul_of_nonneg_right hsumle
      (mul_nonneg (mul_nonneg hk0g (Cstar_nonneg (by omega : 2 ≤ k))) hM0))
  have hJbound : Jk k M
      ≤ (A - 1) / 2 + A⁻¹ * Nk k * (((k : ℝ) - 1) * Cstar k * M) := by
    rw [hJ, hsplit, mul_add, hf2']
    have hneg : A⁻¹ * (∑ r ∈ (Finset.range k).erase 2, f r)
        ≤ A⁻¹ * (Nk k * (((k : ℝ) - 1) * Cstar k * M)) := by
      exact mul_le_mul_of_nonneg_left hrest2 (inv_nonneg.mpr hApos.le)
    linarith
  have hEk : A⁻¹ * Nk k * (((k : ℝ) - 1) * Cstar k * M)
      = Ek k * Cstar k * M := by
    unfold Ek
    dsimp [A]
    field_simp [ne_of_gt (Acoef_pos (by omega : 2 ≤ k))]
  rw [hEk] at hJbound
  exact hJbound

end UniformTuran
