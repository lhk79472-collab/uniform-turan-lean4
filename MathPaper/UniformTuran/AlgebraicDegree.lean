import MathPaper.UniformTuran.Statements
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Corollary `cor:degree`: algebraic degrees for `k = 4, 5, 6`

For `(k, p, r) ∈ {(4, 7, 0), (5, 5, 2), (6, 7, 5)}` and every sufficiently large
odd `q` with `q % p = r`, the uniform Turán density `π_u^(k-2)(S_F^(k))` has
algebraic degree `k - 1` over `ℚ`.

All finite modular checks use pure kernel `decide` (zero `native_decide`, zero
`sorry`, zero new `axiom`).
-/

namespace UniformTuran

open Polynomial Matrix

/-! ### Section 1: General modular degree criterion -/

private lemma poly_eq_of_deg_le {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hc : ∀ i : ℕ, i ≤ n → P.coeff i = Q.coeff i) : P = Q := by
  ext i
  by_cases hi : i ≤ n
  · exact hc i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma leadingCoeff_C_mul_of_ne {R : Type*} [Semiring R] [NoZeroDivisors R]
    {a : R} (ha : a ≠ 0) (P : R[X]) : (C a * P).leadingCoeff = a * P.leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]

/-- If `f : (ZMod p)[X]` is monic of degree `d ∈ {3, 4, 5}`, has no root in
`ZMod p`, and is not divisible by any monic quadratic `X^2 + a X + b`, then `f`
is irreducible over `ZMod p`. -/
lemma irreducible_of_no_root_no_quad {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hmon : f.Monic) (hd3 : 3 ≤ f.natDegree) (hd5 : f.natDegree ≤ 5)
    (hno1 : ∀ r : ZMod p, f.eval r ≠ 0)
    (hno2 : ∀ a b : ZMod p, ¬ (X ^ 2 + C a * X + C b) ∣ f) :
    _root_.Irreducible f := by
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hg0 : g ≠ 0 := fun h0 => hmon.ne_zero (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hmon.ne_zero (by rw [hgh, h0, mul_zero])
    have hdeg : f.natDegree = g.natDegree + h.natDegree := by
      rw [hgh, Polynomial.natDegree_mul hg0 hh0]
    by_cases hg : g.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hg0, hg]; rfl))
    · by_cases hh : h.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hh0, hh]; rfl))
      · exfalso
        have hmin : g.natDegree = 1 ∨ h.natDegree = 1 ∨ g.natDegree = 2 ∨ h.natDegree = 2 := by omega
        have hroot_of_deg1 : ∀ u : (ZMod p)[X], u ∣ f → u.natDegree = 1 → False := fun u hu hdu => by
          have hu0 : u ≠ 0 := fun h0 => hmon.ne_zero (by rcases hu with ⟨w, hw⟩; rw [hw, h0, zero_mul])
          have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
          let r : ZMod p := -u.coeff 0 * u.leadingCoeff⁻¹
          have hu_eq : u = C u.leadingCoeff * (X - C r) := by
            apply poly_eq_of_deg_le (n := 1) (by omega)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C r).le
            · intro i hi
              rcases i with _ | _ | i
              · simp [r]; field_simp [hlc]
              · simp [Polynomial.leadingCoeff, hdu]
              · omega
          rcases hu with ⟨w, hw⟩
          apply hno1 r
          rw [hw, hu_eq]; simp
        have hquad_of_deg2 : ∀ u : (ZMod p)[X], u ∣ f → u.natDegree = 2 → False := fun u hu hdu => by
          have hu0 : u ≠ 0 := fun h0 => hmon.ne_zero (by rcases hu with ⟨w, hw⟩; rw [hw, h0, zero_mul])
          have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
          let a : ZMod p := u.coeff 1 * u.leadingCoeff⁻¹
          let b : ZMod p := u.coeff 0 * u.leadingCoeff⁻¹
          have hu_eq : u = C u.leadingCoeff * (X ^ 2 + C a * X + C b) := by
            apply poly_eq_of_deg_le (n := 2) (by omega)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by compute_degree!)
            · intro i hi
              rcases i with _ | _ | _ | i
              · simp [b]; field_simp [hlc]
              · simp [a]; field_simp [hlc]
              · simp [Polynomial.leadingCoeff, hdu]
              · omega
          rcases hu with ⟨w, hw⟩
          exact hno2 a b ⟨C u.leadingCoeff * w, by
            rw [hw]; conv_lhs => rw [hu_eq]
            ac_rfl⟩
        rcases hmin with h1 | h1 | h2 | h2
        · exact hroot_of_deg1 g ⟨h, hgh⟩ h1
        · exact hroot_of_deg1 h ⟨g, hgh.trans (mul_comm g h)⟩ h1
        · exact hquad_of_deg2 g ⟨h, hgh⟩ h2
        · exact hquad_of_deg2 h ⟨g, hgh.trans (mul_comm g h)⟩ h2

/-- Pseudo-division over `ℤ[X]`: if `R.natDegree = d` and `Q ∈ ℤ[X]` is divisible
by `R` in `ℚ[X]`, then `R.leadingCoeff ^ M * Q = R * U` for some `M : ℕ` and `U ∈ ℤ[X]`. -/
lemma exists_int_mul_dvd_of_rat_dvd {R Q : ℤ[X]} (hR : R ≠ 0)
    (hdvd : R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ)) :
    ∃ (M : ℕ) (U : ℤ[X]), C (R.leadingCoeff ^ M) * Q = R * U := by
  classical
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  -- Prove by strong induction on `Q.natDegree`: subtract `lc(R)`-scaled leading term.
  have haux : ∀ n : ℕ, ∀ P : ℤ[X], P.natDegree ≤ n →
      R.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) →
      ∃ (M : ℕ) (U : ℤ[X]), C (R.leadingCoeff ^ M) * P = R * U := by
    intro n
    induction n with
    | zero =>
      intro P hdeg hd
      by_cases hP : P = 0
      · exact ⟨0, 0, by simp [hP]⟩
      · have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        by_cases hR0 : R.natDegree = 0
        · have hR_eq : R = C R.leadingCoeff := by
            have h0 := Polynomial.eq_C_of_natDegree_eq_zero hR0
            rw [Polynomial.leadingCoeff, hR0]; exact h0
          have hP_eq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
          exact ⟨1, C (P.coeff 0), by
            rw [pow_one, ← hR_eq, ← hP_eq]⟩
        · exfalso
          rcases hd with ⟨W, hW⟩
          have hW0 : W ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hW
            exact hP (Polynomial.map_injective _ Int.cast_injective (by simpa using hW))
          have h1 := congrArg Polynomial.natDegree hW
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
              Polynomial.natDegree_mul (by
                intro h0; exact hR (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))) hW0,
              Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
          omega
    | succ n ih =>
      intro P hdeg hd
      by_cases hP : P = 0
      · exact ⟨0, 0, by simp [hP]⟩
      · by_cases hlt : P.natDegree < R.natDegree
        · exfalso
          rcases hd with ⟨W, hW⟩
          have hW0 : W ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hW
            exact hP (Polynomial.map_injective _ Int.cast_injective (by simpa using hW))
          have h1 := congrArg Polynomial.natDegree hW
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
              Polynomial.natDegree_mul (by
                intro h0; exact hR (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))) hW0,
              Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
          omega
        · let P' : ℤ[X] := C R.leadingCoeff * P - C P.leadingCoeff * X ^ (P.natDegree - R.natDegree) * R
          have hdeg_P' : P'.natDegree ≤ n := by
            by_cases hP'0 : P' = 0
            · simp [hP'0]
            · have hlt_deg : P'.natDegree < P.natDegree := by
                have hle : P'.natDegree ≤ P.natDegree := by
                  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
                  · exact Polynomial.natDegree_C_mul_le _ _
                  · calc (C P.leadingCoeff * X ^ (P.natDegree - R.natDegree) * R).natDegree
                        ≤ (C P.leadingCoeff * X ^ (P.natDegree - R.natDegree)).natDegree + R.natDegree :=
                          Polynomial.natDegree_mul_le
                      _ ≤ (P.natDegree - R.natDegree) + R.natDegree :=
                          Nat.add_le_add_right ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) _
                      _ = P.natDegree := Nat.sub_add_cancel (not_lt.mp hlt)
                have hcoeff0 : P'.coeff P.natDegree = 0 := by
                  dsimp only [P']
                  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
                      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
                  rw [if_pos (Nat.sub_le _ _), Nat.sub_sub_self (not_lt.mp hlt)]
                  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff]
                  ring
                exact lt_of_le_of_ne hle fun heq =>
                  (Polynomial.leadingCoeff_ne_zero.mpr hP'0) (by rw [Polynomial.leadingCoeff, heq, hcoeff0])
              omega
          have hd' : R.map (Int.castRingHom ℚ) ∣ P'.map (Int.castRingHom ℚ) := by
            rcases hd with ⟨W, hW⟩
            refine ⟨C (R.leadingCoeff : ℚ) * W - C (P.leadingCoeff : ℚ) * X ^ (P.natDegree - R.natDegree), ?_⟩
            dsimp [P']
            simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
              Polynomial.map_X, Int.coe_castRingHom]
            rw [hW]; ring
          obtain ⟨M, U, hMU⟩ := ih P' hdeg_P' hd'
          refine ⟨M + 1, U + C (R.leadingCoeff ^ M * P.leadingCoeff) * X ^ (P.natDegree - R.natDegree), ?_⟩
          have hP'_eq : C (R.leadingCoeff ^ M) * P' = R * U := hMU
          dsimp [P'] at hP'_eq
          calc C (R.leadingCoeff ^ (M + 1)) * P
              = C (R.leadingCoeff ^ M) * (C R.leadingCoeff * P - C P.leadingCoeff * X ^ (P.natDegree - R.natDegree) * R)
                + R * (C (R.leadingCoeff ^ M * P.leadingCoeff) * X ^ (P.natDegree - R.natDegree)) := by
                  rw [pow_succ, map_mul, map_mul]; ring
            _ = R * (U + C (R.leadingCoeff ^ M * P.leadingCoeff) * X ^ (P.natDegree - R.natDegree)) := by
                  rw [hP'_eq]; ring
  exact haux Q.natDegree Q le_rfl hdvd

/-- General modular degree criterion: if `R ∈ ℤ[X]` has degree `d` with leading
coefficient prime to `p`, irreducible mod `p`, vanishes at `xstar : ℝ`, and the
powers `1, v, ..., v^{d-1}` of `v ≡ W / (n + 3X)^k mod f` are linearly independent
over `ZMod p`, then `α = W(xstar) / (n + 3 xstar)^k` has algebraic degree `d` over `ℚ`. -/
theorem degree_eq_of_mod_prime {p k d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (R W : ℤ[X]) (n : ℤ) (xstar α : ℝ)
    (hRdeg : R.natDegree = d)
    (hRlc : ¬ ((p : ℤ) ∣ R.leadingCoeff))
    (hxroot : Polynomial.aeval xstar R = 0)
    (hden : (n : ℝ) + 3 * xstar ≠ 0)
    (hα : α = Polynomial.aeval xstar W / ((n : ℝ) + 3 * xstar) ^ k)
    (f v : (ZMod p)[X])
    (hf_def : f = C ((R.leadingCoeff : ZMod p)⁻¹) * R.map (Int.castRingHom (ZMod p)))
    (hf_irr : _root_.Irreducible f)
    (hcop : ¬ f.IsRoot (-(n : ZMod p) * (3 : ZMod p)⁻¹))
    (h3 : (3 : ZMod p) ≠ 0)
    (hv : f ∣ (C (n : ZMod p) + C 3 * X) ^ k * v - W.map (Int.castRingHom (ZMod p)))
    (hlind : ∀ c : Fin d → ZMod p,
      f ∣ (∑ i : Fin d, C (c i) * v ^ i.val) → ∀ i : Fin d, c i = 0) :
    IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree = d ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℝ)) = d := by
  have hlc_mod : (R.leadingCoeff : ZMod p) ≠ 0 := by
    intro h0
    exact hRlc ((ZMod.intCast_zmod_eq_zero_iff_dvd R.leadingCoeff p).mp h0)
  have hR_ne : R ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hRdeg; omega
  have hRlc_Q : (R.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hR_ne
  let Rq : ℚ[X] := C (R.leadingCoeff : ℚ)⁻¹ * R.map (Int.castRingHom ℚ)
  have hRq_mon : Rq.Monic := by
    dsimp [Rq]
    rw [Polynomial.Monic, leadingCoeff_C_mul_of_ne (inv_ne_zero hRlc_Q),
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    simp [hRlc_Q]
  have hRq_deg : Rq.natDegree = d := by
    dsimp [Rq]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hRlc_Q),
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hRdeg]
  have hRq_root : Polynomial.aeval xstar Rq = 0 := by
    dsimp [Rq]; rw [map_mul, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := RingHom.ext fun z => by simp
    rw [hcomp]; change _ * Polynomial.aeval xstar R = 0
    rw [hxroot, mul_zero]
  have hx_int : IsIntegral ℚ xstar := ⟨Rq, hRq_mon, hRq_root⟩
  -- Show `minpoly ℚ xstar = Rq` (since `f` is irreducible mod `p`, `Rq` is irreducible over `ℚ`!).
  have hmin_eq_Rq : minpoly ℚ xstar = Rq := by
    have hdvd : minpoly ℚ xstar ∣ Rq := minpoly.dvd ℚ xstar hRq_root
    have hm_mon := minpoly.monic hx_int
    have hm_pos : 1 ≤ (minpoly ℚ xstar).natDegree := minpoly.natDegree_pos hx_int
    by_cases hfull : (minpoly ℚ xstar).natDegree = d
    · rcases hdvd with ⟨w, hw⟩
      have hw0 : w ≠ 0 := fun h0 => hRq_mon.ne_zero (by rw [hw, h0, mul_zero])
      have hwd : w.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hw
        rw [Polynomial.natDegree_mul hm_mon.ne_zero hw0, hfull, hRq_deg] at this; omega
      have hwc : w = C (w.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hwd
      have h1 : (1 : ℚ) = w.coeff 0 := by
        have := congrArg Polynomial.leadingCoeff hw
        rw [hRq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hm_mon.leadingCoeff, one_mul] at this
        have hlcw : w.leadingCoeff = w.coeff 0 := by rw [hwc, Polynomial.leadingCoeff_C, Polynomial.coeff_C_zero]
        rwa [hlcw] at this
      rw [hwc, ← h1, map_one, mul_one] at hw
      exact hw.symm
    · exfalso
      -- Actually prove `Rq` divides any `P ∈ ℤ[X]` vanishing at `xstar`? Wait: we prove `Rq` is irreducible directly via Gauss's lemma!
      have hmin_deg_lt : (minpoly ℚ xstar).natDegree < d := by
        have hle := Polynomial.natDegree_le_of_dvd hdvd hRq_mon.ne_zero
        omega
      -- Clear denominators of `minpoly ℚ xstar` to get primitive `M0 ∈ ℤ[X]` dividing `R` over `ℚ`, hence over `ℤ`!
      -- Even simpler: prove `Irreducible Rq` by showing `f = (R.map mod p) * lc⁻¹` is irreducible, so any factorization
      -- `Rq = A * B` in `ℚ[X]` clears to `s * R = A0 * B0` in `ℤ[X]` (primitive `A0, B0`, Gauss), giving `f = ā * b̄`!
      rcases hdvd with ⟨S, hRS⟩
      -- Use `Polynomial.IsPrimitive.dvd_iff_map_dvd` — let's prove `Rq` is irreducible cleanly!
      have hRq_irr : _root_.Irreducible Rq := by
        refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
        · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        · have hA0 : A ≠ 0 := fun h => hRq_mon.ne_zero (by rw [hAB, h, zero_mul])
          have hB0 : B ≠ 0 := fun h => hRq_mon.ne_zero (by rw [hAB, h, mul_zero])
          -- Clear denominators and divide by content to get primitive `A1, B1 ∈ ℤ[X]`.
          have hprim_of_rat : ∀ P : ℚ[X], P ≠ 0 →
              ∃ (r : ℚ) (P1 : ℤ[X]), r ≠ 0 ∧ P1.IsPrimitive ∧ P1.natDegree = P.natDegree ∧
                P = C r * P1.map (Int.castRingHom ℚ) := by
            intro P hP
            let D : ℕ := (Finset.range (P.natDegree + 1)).prod (fun i => (P.coeff i).den)
            have hDpos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
            let Pint : ℤ[X] := ∑ i ∈ Finset.range (P.natDegree + 1),
              C ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)) * X ^ i
            have hPint_map : Pint.map (Int.castRingHom ℚ) = C (D : ℚ) * P := by
              ext i
              simp only [Pint, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom,
                coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              by_cases hi : i < P.natDegree + 1
              · rw [Finset.sum_eq_single i]
                · simp only [ite_true, mul_one]
                  have hdvd := Finset.dvd_prod_of_mem (fun j => (P.coeff j).den) (Finset.mem_range.mpr hi)
                  rw [Int.cast_mul, Int.cast_natCast,
                      Nat.cast_div hdvd (by exact_mod_cast (P.coeff i).pos.ne')]
                  have hpos : ((P.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (P.coeff i).pos.ne'
                  have hnum' : ((P.coeff i).num : ℚ) = P.coeff i * ((P.coeff i).den : ℚ) :=
                    (div_eq_iff hpos).mp (Rat.num_div_den (P.coeff i))
                  rw [hnum']; field_simp [hpos]; rfl
                · intro j _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_range.mpr hi) h
              · rw [Finset.sum_eq_zero (fun j hj => by
                  have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
                  rw [if_neg hji.symm, mul_zero])]
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), mul_zero]
            have hPint_ne : Pint ≠ 0 := fun h0 => by
              rw [h0, Polynomial.map_zero] at hPint_map
              have hne : C (D : ℚ) * P ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hDpos.ne')) hP
              exact hne hPint_map.symm
            let g : ℤ := Pint.content
            have hg_ne : g ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hPint_ne
            refine ⟨(g : ℚ) / (D : ℚ), Pint.primPart,
              div_ne_zero (by exact_mod_cast hg_ne) (by exact_mod_cast hDpos.ne'),
              Polynomial.isPrimitive_primPart Pint, ?_, ?_⟩
            · have h1 := Pint.eq_C_content_mul_primPart
              have hdeg1 := congrArg Polynomial.natDegree h1
              rw [Polynomial.natDegree_C_mul hg_ne] at hdeg1
              have hdeg2 := congrArg Polynomial.natDegree hPint_map
              rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
                  Polynomial.natDegree_C_mul (by exact_mod_cast hDpos.ne')] at hdeg2
              omega
            · have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) Pint.eq_C_content_mul_primPart
              simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at h1
              rw [hPint_map] at h1
              have hD_Q : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
              have h2 := congrArg (fun t => C (D : ℚ)⁻¹ * t) h1
              simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_Q, map_one, one_mul] at h2
              rw [h2, div_eq_inv_mul]
          obtain ⟨rA, A1, hrA, hA1_prim, hA1_deg, hA_eq⟩ := hprim_of_rat A hA0
          obtain ⟨rB, B1, hrB, hB1_prim, hB1_deg, hB_eq⟩ := hprim_of_rat B hB0
          have hAB_prim : (A1 * B1).IsPrimitive := hA1_prim.mul hB1_prim
          have hrel : R.map (Int.castRingHom ℚ)
              = C ((R.leadingCoeff : ℚ) * (rA * rB)) * (A1 * B1).map (Int.castRingHom ℚ) := by
            have h1 := congrArg (fun t => C (R.leadingCoeff : ℚ) * t) hAB
            dsimp [Rq] at h1
            simp only [← mul_assoc, ← map_mul, mul_inv_cancel₀ hRlc_Q, map_one, one_mul] at h1
            rw [h1, hA_eq, hB_eq, Polynomial.map_mul]; simp only [map_mul]; ring
          -- Clear denominator of `s := R.leadingCoeff * rA * rB` and compare contents.
          let s : ℚ := (R.leadingCoeff : ℚ) * (rA * rB)
          have hs_ne : s ≠ 0 := mul_ne_zero hRlc_Q (mul_ne_zero hrA hrB)
          have hscaled : (C (s.den : ℤ) * R).map (Int.castRingHom ℚ)
              = (C s.num * (A1 * B1)).map (Int.castRingHom ℚ) := by
            simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
            rw [hrel]
            have hpos : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
            have hnum' : (s.num : ℚ) = s * (s.den : ℚ) :=
              (div_eq_iff hpos).mp (Rat.num_div_den s)
            change C (s.den : ℚ) * (C s * _) = _
            rw [← mul_assoc, ← map_mul, mul_comm (s.den : ℚ) s, ← hnum', Polynomial.map_mul]
          have hscaledZ : C (s.den : ℤ) * R = C s.num * (A1 * B1) :=
            Polynomial.map_injective _ Int.cast_injective hscaled
          have hnum_dvd : s.num ∣ (s.den : ℤ) * R.leadingCoeff := by
            have h1 := congrArg (fun P => P.coeff R.natDegree) hscaledZ
            simp only [Polynomial.coeff_C_mul] at h1
            have hdeg_AB : (A1 * B1).natDegree = R.natDegree := by
              have := congrArg Polynomial.natDegree hrel
              rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
                  Polynomial.natDegree_C_mul hs_ne,
                  Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at this
              exact this.symm
            exact ⟨(A1 * B1).leadingCoeff, by
              have h2 : (A1 * B1).coeff R.natDegree = (A1 * B1).leadingCoeff := by
                rw [Polynomial.leadingCoeff, hdeg_AB]
              rw [h2] at h1
              exact h1⟩
          -- Since `gcd(s.num, s.den) = 1`, `s.num ∣ R.leadingCoeff`, hence `¬ p ∣ s.num`!
          have hcop_s : IsCoprime s.num (s.den : ℤ) :=
            Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using s.reduced)
          have hs_num_dvd_lc : s.num ∣ R.leadingCoeff :=
            hcop_s.dvd_of_dvd_mul_left hnum_dvd
          have hp_not_snum : ¬ (p : ℤ) ∣ s.num := fun h => hRlc (dvd_trans h hs_num_dvd_lc)
          have hden_eq1 : s.den = 1 := by
            have hcont := congrArg Polynomial.content hscaledZ
            rw [Polynomial.content_C_mul, Polynomial.content_C_mul, hAB_prim.content_eq_one, mul_one] at hcont
            have hnat := congrArg Int.natAbs hcont
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
            have hnorm_abs : ∀ z : ℤ, (normalize z).natAbs = z.natAbs := fun z => by
              rcases (normalize_associated z).symm with ⟨u, hu⟩
              have h1 : (u : ℤ).natAbs = 1 := by
                have hd : (u : ℤ) ∣ 1 := u.isUnit.dvd
                exact Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
              rw [← hu, Int.natAbs_mul, h1, mul_one]
            rw [hnorm_abs, hnorm_abs] at hnat
            have hd1 : s.den ∣ s.num.natAbs := ⟨R.content.natAbs, hnat.symm⟩
            exact Nat.eq_one_of_dvd_coprimes s.reduced hd1 (dvd_refl s.den)
          rw [hden_eq1, Nat.cast_one, map_one, one_mul] at hscaledZ
          have hlc_prod : R.leadingCoeff = s.num * (A1.leadingCoeff * B1.leadingCoeff) := by
            have h1 := congrArg Polynomial.leadingCoeff hscaledZ
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_mul] at h1
            exact h1
          have hp_not_lcA : ¬ (p : ℤ) ∣ A1.leadingCoeff := fun h =>
            hRlc (by rw [hlc_prod]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
          have hp_not_lcB : ¬ (p : ℤ) ∣ B1.leadingCoeff := fun h =>
            hRlc (by rw [hlc_prod]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
          have hmod := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hscaledZ
          simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at hmod
          have hs_mod : (s.num : ZMod p) ≠ 0 := fun h0 =>
            hp_not_snum ((ZMod.intCast_zmod_eq_zero_iff_dvd s.num p).mp h0)
          have hf_fac : f = (C ((R.leadingCoeff : ZMod p)⁻¹ * (s.num : ZMod p))
                * A1.map (Int.castRingHom (ZMod p))) * B1.map (Int.castRingHom (ZMod p)) := by
            rw [hf_def, hmod]; simp [map_mul]; ring
          have hlcA_mod : (A1.leadingCoeff : ZMod p) ≠ 0 := fun h0 =>
            hp_not_lcA ((ZMod.intCast_zmod_eq_zero_iff_dvd A1.leadingCoeff p).mp h0)
          have hlcB_mod : (B1.leadingCoeff : ZMod p) ≠ 0 := fun h0 =>
            hp_not_lcB ((ZMod.intCast_zmod_eq_zero_iff_dvd B1.leadingCoeff p).mp h0)
          have hdegA_mod : (A1.map (Int.castRingHom (ZMod p))).natDegree = A.natDegree := by
            rw [Polynomial.natDegree_map_eq_iff.mpr (Or.inl (by simpa using hlcA_mod)), hA1_deg]
          have hdegB_mod : (B1.map (Int.castRingHom (ZMod p))).natDegree = B.natDegree := by
            rw [Polynomial.natDegree_map_eq_iff.mpr (Or.inl (by simpa using hlcB_mod)), hB1_deg]
          rcases hf_irr.isUnit_or_isUnit hf_fac with huA | huB
          · left
            have hd0 := Polynomial.natDegree_eq_zero_of_isUnit huA
            rw [Polynomial.natDegree_C_mul (mul_ne_zero (inv_ne_zero hlc_mod) hs_mod), hdegA_mod] at hd0
            exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hA0, hd0]; rfl)
          · right
            have hd0 := Polynomial.natDegree_eq_zero_of_isUnit huB
            rw [hdegB_mod] at hd0
            exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hB0, hd0]; rfl)
      have hdvd_ir := hRq_irr.dvd_iff.mp ⟨S, hRS⟩
      rcases hdvd_ir with h1 | h1
      · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit h1
        omega
      · rcases h1 with ⟨u, hu⟩
        have hS0 : S ≠ 0 := fun h0 => hRq_mon.ne_zero (by rw [hRS, h0, mul_zero])
        have hdeg : Rq.natDegree = (minpoly ℚ xstar).natDegree := by
          rw [← hu, Polynomial.natDegree_mul (hRq_mon.ne_zero) u.ne_zero,
              Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
        omega
  have hα_mem : α ∈ IntermediateField.adjoin ℚ ({xstar} : Set ℝ) := by
    rw [hα]
    refine div_mem ?_ (pow_mem (add_mem (algebraMap_mem _ (n : ℚ)) (mul_mem (algebraMap_mem _ (3 : ℚ)) (IntermediateField.mem_adjoin_simple_self ℚ xstar))) k)
    rw [Polynomial.aeval_def]
    have hW_mem : ∀ P : ℤ[X], Polynomial.eval₂ (algebraMap ℤ ℝ) xstar P ∈ IntermediateField.adjoin ℚ ({xstar} : Set ℝ) := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q ihP ihQ => simp only [Polynomial.eval₂_add]; exact add_mem ihP ihQ
      | monomial i a =>
        simp only [Polynomial.eval₂_monomial]
        exact mul_mem (by simpa using algebraMap_mem (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)) (a : ℚ))
          (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ xstar) i)
    exact hW_mem W
  have hα_int : IsIntegral ℚ α := by
    haveI : Module.Finite ℚ (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)) :=
      IntermediateField.adjoin.finiteDimensional hx_int
    let α' : IntermediateField.adjoin ℚ ({xstar} : Set ℝ) := ⟨α, hα_mem⟩
    have hα'_int : IsIntegral ℚ α' := Algebra.IsIntegral.isIntegral α'
    exact hα'_int.map (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)).val
  have hdeg_le : (minpoly ℚ α).natDegree ≤ d := by
    haveI : Module.Finite ℚ (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)) :=
      IntermediateField.adjoin.finiteDimensional hx_int
    have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)) = d := by
      rw [IntermediateField.adjoin.finrank hx_int, hmin_eq_Rq, hRq_deg]
    let α' : IntermediateField.adjoin ℚ ({xstar} : Set ℝ) := ⟨α, hα_mem⟩
    have hle : (minpoly ℚ α').natDegree ≤
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)) :=
      minpoly.natDegree_le α'
    have heq_mp : minpoly ℚ α' = minpoly ℚ α :=
      (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({xstar} : Set ℝ)).val Subtype.val_injective α').symm
    rw [heq_mp, hfin] at hle
    exact hle
  have hdeg_ge : d ≤ (minpoly ℚ α).natDegree := by
    by_contra hlt; push Not at hlt
    let P := minpoly ℚ α
    have hP_ne : P ≠ 0 := (minpoly.monic hα_int).ne_zero
    have hP_root : Polynomial.aeval α P = 0 := minpoly.aeval ℚ α
    -- Clear denominators of `P` to get a nonzero `P_int ∈ ℤ[X]` of degree `< d` not divisible by `p`.
    let D : ℕ := (Finset.range d).prod (fun i => (P.coeff i).den)
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
    let c0 : Fin d → ℤ := fun i => (P.coeff i.val).num * ((D / (P.coeff i.val).den : ℕ) : ℤ)
    have hc0_eq : ∀ i : Fin d, (c0 i : ℚ) = (D : ℚ) * P.coeff i.val := fun i => by
      have hdvd : (P.coeff i.val).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr i.isLt)
      dsimp only [c0]
      rw [Int.cast_mul, Int.cast_natCast]
      have hdiv : ((D / (P.coeff i.val).den : ℕ) : ℚ) = (D : ℚ) / ((P.coeff i.val).den : ℚ) :=
        Nat.cast_div hdvd (by exact_mod_cast (P.coeff i.val).pos.ne')
      have hpos : ((P.coeff i.val).den : ℚ) ≠ 0 := by exact_mod_cast (P.coeff i.val).pos.ne'
      have hnum' : ((P.coeff i.val).num : ℚ) = P.coeff i.val * ((P.coeff i.val).den : ℚ) :=
        (div_eq_iff hpos).mp (Rat.num_div_den (P.coeff i.val))
      rw [hdiv, hnum']; field_simp [hpos]
    have hc0_ne : ∃ i : Fin d, c0 i ≠ 0 := by
      have hlc_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      refine ⟨⟨P.natDegree, hlt⟩, fun h0 => hlc_ne ?_⟩
      have := hc0_eq ⟨P.natDegree, hlt⟩
      rw [h0, Int.cast_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast hD_pos.ne')
    -- Divide out the common gcd `g` of `c0 i` so `c i` are not all divisible by `p`.
    let g : ℕ := (Finset.univ : Finset (Fin d)).gcd (fun i => (c0 i).natAbs)
    have hg_pos : 0 < g := by
      obtain ⟨i0, hi0⟩ := hc0_ne
      exact Nat.pos_of_ne_zero fun h0 => by
        have := Finset.gcd_eq_zero_iff.mp h0 i0 (Finset.mem_univ i0)
        exact hi0 (Int.natAbs_eq_zero.mp this)
    let c : Fin d → ℤ := fun i => c0 i / (g : ℤ)
    have hc_mul : ∀ i : Fin d, (g : ℤ) * c i = c0 i := fun i =>
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
    have hc_not_all_dvd : ¬ ∀ i : Fin d, (p : ℤ) ∣ c i := fun hall => by
      have hpg : p * g ∣ g := by
        refine Finset.dvd_gcd fun i _ => ?_
        have h1 : (p : ℤ) * (g : ℤ) ∣ c0 i := by
          rw [← hc_mul i, mul_comm (p : ℤ) (g : ℤ)]
          exact mul_dvd_mul_left (g : ℤ) (hall i)
        have h2 : p * g ∣ (c0 i).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr h1
          simpa [Int.natAbs_mul] using this
        exact h2
      have hle := Nat.le_of_dvd hg_pos hpg
      have hp2 := (Fact.out : p.Prime).two_le
      nlinarith
    have hc_sum_zero : (∑ i : Fin d, (c i : ℝ) * α ^ i.val) = 0 := by
      have hP_sum : (∑ i : Fin d, (P.coeff i.val : ℝ) * α ^ i.val) = 0 := by
        have := hP_root
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at this
        have hsum_eq : (∑ i ∈ Finset.range (P.natDegree + 1), (algebraMap ℚ ℝ (P.coeff i)) * α ^ i)
            = ∑ i ∈ Finset.range d, (P.coeff i : ℝ) * α ^ i := by
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))
          intro i _ hi
          have hgt : P.natDegree < i := by
            have hnot : ¬ i < P.natDegree + 1 := Finset.mem_range.not.mp hi
            omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [Fin.sum_univ_eq_sum_range (fun i => (P.coeff i : ℝ) * α ^ i) d]
        exact hsum_eq.symm.trans this
      have hscale : (D : ℝ) * (∑ i : Fin d, (P.coeff i.val : ℝ) * α ^ i.val)
          = (g : ℝ) * (∑ i : Fin d, (c i : ℝ) * α ^ i.val) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have h1 : (D : ℝ) * (P.coeff i.val : ℝ) = (c0 i : ℝ) := by exact_mod_cast (hc0_eq i).symm
        have h2 : (c0 i : ℝ) = (g : ℝ) * (c i : ℝ) := by exact_mod_cast (hc_mul i).symm
        rw [← mul_assoc, h1, h2, mul_assoc]
      rw [hP_sum, mul_zero] at hscale
      exact (mul_eq_zero.mp hscale.symm).resolve_left (by exact_mod_cast hg_pos.ne')
    -- Multiply by `(n + 3 xstar)^(k * (d - 1))` to get `Q ∈ ℤ[X]` vanishing at `xstar`.
    let lin : ℤ[X] := C n + C 3 * X
    let Q : ℤ[X] := ∑ i : Fin d, C (c i) * W ^ i.val * lin ^ (k * (d - 1 - i.val))
    have hQ_root : Polynomial.aeval xstar Q = 0 := by
      have hD_eq : Polynomial.aeval xstar lin = (n : ℝ) + 3 * xstar := by
        simp only [lin, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
          map_intCast, map_ofNat]
      have hmul := congrArg (fun z : ℝ => ((n : ℝ) + 3 * xstar) ^ (k * (d - 1)) * z) hc_sum_zero
      rw [mul_zero, Finset.mul_sum] at hmul
      dsimp [Q]; simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, hD_eq]
      rw [← hmul]
      apply Finset.sum_congr rfl; intro i _
      have hi : i.val ≤ d - 1 := by omega
      rw [hα, div_pow, ← pow_mul]
      have hsplit : k * (d - 1) = k * i.val + k * (d - 1 - i.val) := by
        rw [← mul_add, Nat.add_sub_cancel' hi]
      rw [hsplit, pow_add]
      have hne : ((n : ℝ) + 3 * xstar) ^ (k * i.val) ≠ 0 := pow_ne_zero _ hden
      simp only [eq_intCast, map_intCast, map_ofNat, mul_assoc]
      rw [mul_comm (Polynomial.aeval xstar W ^ i.val)]; field_simp [hne]
    have hRq_dvd_Q : R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
      have hQ_map_root : Polynomial.aeval xstar (Q.map (Int.castRingHom ℚ)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
          RingHom.ext fun z => by simp
        rw [hcomp]
        simpa [Polynomial.aeval_def] using hQ_root
      have hd1 : minpoly ℚ xstar ∣ Q.map (Int.castRingHom ℚ) := minpoly.dvd ℚ xstar hQ_map_root
      rw [hmin_eq_Rq] at hd1
      exact (dvd_trans ⟨C (R.leadingCoeff : ℚ)⁻¹, by dsimp [Rq]; ring⟩ hd1)
    obtain ⟨M, U, hMU⟩ := exists_int_mul_dvd_of_rat_dvd hR_ne hRq_dvd_Q
    -- Reduce `C (R.leadingCoeff ^ M) * Q = R * U` modulo `p`.
    have hf_dvd_Q : f ∣ Q.map (Int.castRingHom (ZMod p)) := by
      have hmod := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hMU
      simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_pow] at hmod
      have hlcM : ((R.leadingCoeff : ZMod p) ^ M) ≠ 0 := pow_ne_zero M hlc_mod
      have hRm : R.map (Int.castRingHom (ZMod p)) = C (R.leadingCoeff : ZMod p) * f := by
        rw [hf_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_mod, map_one, one_mul]
      rw [hRm] at hmod
      refine ⟨C ((R.leadingCoeff : ZMod p) ^ M)⁻¹ * (C (R.leadingCoeff : ZMod p) * U.map (Int.castRingHom (ZMod p))), ?_⟩
      have h1 := congrArg (fun t => C ((R.leadingCoeff : ZMod p) ^ M)⁻¹ * t) hmod
      have hinv_c : C ((R.leadingCoeff : ZMod p) ^ M)⁻¹ * C ((R.leadingCoeff : ZMod p) ^ M) = (1 : (ZMod p)[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hlcM, map_one]
      rw [← mul_assoc, hinv_c, one_mul] at h1
      rw [h1]; ring
    -- Replace `W ≡ lin^k * v (mod f)` and cancel the coprime factor `lin^(k*(d-1))`.
    let linP : (ZMod p)[X] := C (n : ZMod p) + C 3 * X
    have hlinP_eq : lin.map (Int.castRingHom (ZMod p)) = linP := by
      simp [lin, linP, map_ofNat]
    have hQ_congr : f ∣ Q.map (Int.castRingHom (ZMod p))
        - linP ^ (k * (d - 1)) * ∑ i : Fin d, C (c i : ZMod p) * v ^ i.val := by
      have hdiff : Q.map (Int.castRingHom (ZMod p))
            - linP ^ (k * (d - 1)) * ∑ i : Fin d, C (c i : ZMod p) * v ^ i.val
          = ∑ i : Fin d, C (c i : ZMod p) * linP ^ (k * (d - 1 - i.val))
              * (W.map (Int.castRingHom (ZMod p)) ^ i.val - (linP ^ k * v) ^ i.val) := by
        dsimp [Q]; simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Int.coe_castRingHom, hlinP_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hi : i.val ≤ d - 1 := by omega
        have hsplit : k * (d - 1) = k * i.val + k * (d - 1 - i.val) := by
          rw [← mul_add, Nat.add_sub_cancel' hi]
        rw [mul_pow, ← pow_mul, hsplit, pow_add]; ring
      rw [hdiff]
      refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
      have hdvd1 : f ∣ W.map (Int.castRingHom (ZMod p)) - linP ^ k * v := by
        have := dvd_neg.mpr hv; simpa [linP] using this
      exact dvd_trans hdvd1 (sub_dvd_pow_sub_pow _ _ i.val)
    have hf_dvd_prod : f ∣ linP ^ (k * (d - 1)) * ∑ i : Fin d, C (c i : ZMod p) * v ^ i.val := by
      have := dvd_sub hf_dvd_Q hQ_congr
      simpa using this
    have hcop_lin : IsCoprime f linP := by
      refine hf_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hlin_ne : linP ≠ 0 := fun h0 => h3 (by
        have hc1 := congrArg (fun P => P.coeff 1) h0
        change (C (n : ZMod p) + C 3 * X).coeff 1 = (0 : (ZMod p)[X]).coeff 1 at hc1
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_zero] at hc1
        simpa using hc1)
      have hdeg_lin : linP.natDegree ≤ 1 := by dsimp [linP]; compute_degree!
      have hle := Polynomial.natDegree_le_of_dvd hdvd hlin_ne
      have hf_deg' : f.natDegree = d := by
        rw [hf_def, Polynomial.natDegree_C_mul (inv_ne_zero hlc_mod),
            Polynomial.natDegree_map_eq_iff.mpr (Or.inl (by simpa using hlc_mod)), hRdeg]
      -- If `d = 1`, use `hcop`; for `d ≥ 2`, `f ∣ linP` is impossible by degree.
      by_cases hd1 : d = 1
      · rcases hdvd with ⟨w, hw⟩
        have h1 : linP = C (3 : ZMod p) * (X - C (-(n : ZMod p) * (3 : ZMod p)⁻¹)) := by
          dsimp [linP]; rw [mul_sub, ← map_mul]
          have : (3 : ZMod p) * (-(n : ZMod p) * (3 : ZMod p)⁻¹) = -(n : ZMod p) := by
            field_simp [h3]
          rw [this, map_neg]; ring
        have hdeg_w : w.natDegree = 0 := by
          have hw0 : w ≠ 0 := fun h0 => hlin_ne (by rw [hw, h0, mul_zero])
          have hf0 : f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hw; exact hlin_ne hw
          have h2 := congrArg Polynomial.natDegree hw
          rw [Polynomial.natDegree_mul hf0 hw0, hf_deg', hd1] at h2
          omega
        have hw_eq : w = C (w.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_w
        have hw0_ne : w.coeff 0 ≠ 0 := fun h0 => hlin_ne (by rw [hw, hw_eq, h0, map_zero, mul_zero])
        apply hcop; rw [Polynomial.IsRoot.def]
        have hev := congrArg (Polynomial.eval (-(n : ZMod p) * (3 : ZMod p)⁻¹)) hw
        rw [h1] at hev; rw [hw_eq] at hev
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_right hw0_ne
      · omega
    have hf_dvd_sum : f ∣ ∑ i : Fin d, C (c i : ZMod p) * v ^ i.val :=
      (IsCoprime.pow_right (n := k * (d - 1)) hcop_lin).dvd_of_dvd_mul_left hf_dvd_prod
    have hall0 := hlind (fun i => (c i : ZMod p)) hf_dvd_sum
    exact hc_not_all_dvd fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mp (hall0 i)
  have hdeg_eq : (minpoly ℚ α).natDegree = d := le_antisymm hdeg_le hdeg_ge
  exact ⟨hα_int, hdeg_eq, (IntermediateField.adjoin.finrank hα_int).trans hdeg_eq⟩

/-! ### Section 2: Helper for linear independence modulo `f` via invertible matrix -/

/-- If the coordinate rows of `1, v, ..., v^{d-1}` mod `f` in the power basis
`1, X, ..., X^{d-1}` form a matrix `M` whose transpose has a left inverse `N`
over `ZMod p`, then `1, v, ..., v^{d-1}` are linearly independent mod `f`. -/
lemma lind_of_matrix_left_inv {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (f v : (ZMod p)[X]) (M N : Matrix (Fin d) (Fin d) (ZMod p))
    (hinv : N * Mᵀ = 1)
    (hrows : ∀ i : Fin d, f ∣ v ^ i.val - ∑ j : Fin d, C (M i j) * X ^ j.val)
    (hf_deg : f.natDegree = d) :
    ∀ c : Fin d → ZMod p, f ∣ (∑ i : Fin d, C (c i) * v ^ i.val) → ∀ i : Fin d, c i = 0 := by
  intro c hdvd
  let rem : (ZMod p)[X] := ∑ j : Fin d, C (∑ i : Fin d, c i * M i j) * X ^ j.val
  have hdiff : f ∣ (∑ i : Fin d, C (c i) * v ^ i.val) - rem := by
    have heq : (∑ i : Fin d, C (c i) * v ^ i.val) - rem
        = ∑ i : Fin d, C (c i) * (v ^ i.val - ∑ j : Fin d, C (M i j) * X ^ j.val) := by
      dsimp only [rem]
      have hlhs : ∑ i : Fin d, C (c i) * (v ^ i.val - ∑ j : Fin d, C (M i j) * X ^ j.val)
          = (∑ i : Fin d, C (c i) * v ^ i.val) - ∑ i : Fin d, ∑ j : Fin d, C (c i * M i j) * X ^ j.val := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul]
      have hrhs : ∑ j : Fin d, C (∑ i : Fin d, c i * M i j) * X ^ j.val
          = ∑ i : Fin d, ∑ j : Fin d, C (c i * M i j) * X ^ j.val := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [map_sum, Finset.sum_mul]
      rw [hlhs, hrhs]
    rw [heq]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hrows i) _
  have hf_rem : f ∣ rem := by
    have h1 := dvd_sub hdvd hdiff
    simpa [sub_sub_cancel] using h1
  have hrem0 : rem = 0 := by
    by_contra hne
    have hle : rem.natDegree < d := by
      have hle' : rem.natDegree ≤ d - 1 := by
        dsimp only [rem]
        exact (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by
          calc (C (∑ i : Fin d, c i * M i j) * X ^ j.val).natDegree
              ≤ (X ^ j.val : (ZMod p)[X]).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ ≤ j.val := Polynomial.natDegree_X_pow_le j.val
            _ ≤ d - 1 := by omega)
      omega
    have hge := Polynomial.natDegree_le_of_dvd hf_rem hne
    omega
  have hvec : Mᵀ.mulVec c = 0 := by
    funext j
    have hc : rem.coeff j.val = 0 := by rw [hrem0, Polynomial.coeff_zero]
    dsimp only [rem] at hc
    rw [coeff_finset_sum] at hc
    rw [Finset.sum_eq_single j] at hc
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc
      change ∑ i : Fin d, M i j * c i = 0
      simpa [mul_comm] using hc
    · intro j' _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Fin.val_ne_of_ne hne.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin d) (Fin d) (ZMod p)).mulVec c := (Matrix.one_mulVec c).symm
      _ = (N * Mᵀ).mulVec c := by rw [hinv]
      _ = N.mulVec (Mᵀ.mulVec c) := (Matrix.mulVec_mulVec c N Mᵀ).symm
      _ = N.mulVec 0 := by rw [hvec]
      _ = 0 := Matrix.mulVec_zero N
  intro i; exact congrFun hc0 i

/-! ### Section 3: Explicit instances `k = 4, 5, 6` -/

private lemma int_C_eq_cast (a : ℤ) : (C a : ℤ[X]) = (a : ℤ[X]) := by
  simpa using (Polynomial.C_eq_intCast (R := ℤ) a)

private lemma nat_cast_int_mod_eq {p r n : ℕ} (h : n % p = r) :
    (n : ZMod p) = (r : ZMod p) := by
  rw [← Nat.div_add_mod n p, h]; simp [ZMod.natCast_self]

private lemma zmod_int_sub_three {p q r : ℕ} (hq : 3 ≤ q) (h : (q - 3) % p = r) :
    (((q - 3 : ℕ) : ℤ) : ZMod p) = (r : ZMod p) := by
  simp only [Int.cast_natCast]; exact nat_cast_int_mod_eq h

private instance factPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma Pj_eq_0 (y : ℝ) : Pj 0 y = 1 := by simp [Pj, Nat.stirlingSecond]
lemma Pj_eq_1 (y : ℝ) : Pj 1 y = y := by
  unfold Pj; simp [Finset.sum_range_succ, Nat.stirlingSecond]
lemma Pj_eq_2 (y : ℝ) : Pj 2 y = y ^ 2 - y := by
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num [Nat.stirlingSecond]; ring
lemma Pj_eq_3 (y : ℝ) : Pj 3 y = y ^ 3 - 3 * y ^ 2 + 3 * y := by
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have s0 : Nat.stirlingSecond 3 0 = 0 := by decide
  have s1 : Nat.stirlingSecond 3 1 = 1 := by decide
  have s2 : Nat.stirlingSecond 3 2 = 3 := by decide
  have s3 : Nat.stirlingSecond 3 3 = 1 := by decide
  rw [s0, s1, s2, s3]; push_cast; ring
lemma Pj_eq_4 (y : ℝ) : Pj 4 y = y ^ 4 - 6 * y ^ 3 + 15 * y ^ 2 - 13 * y := by
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have s0 : Nat.stirlingSecond 4 0 = 0 := by decide
  have s1 : Nat.stirlingSecond 4 1 = 1 := by decide
  have s2 : Nat.stirlingSecond 4 2 = 7 := by decide
  have s3 : Nat.stirlingSecond 4 3 = 6 := by decide
  have s4 : Nat.stirlingSecond 4 4 = 1 := by decide
  rw [s0, s1, s2, s3, s4]; push_cast; ring
lemma Pj_eq_5 (y : ℝ) : Pj 5 y = y ^ 5 - 10 * y ^ 4 + 45 * y ^ 3 - 95 * y ^ 2 + 75 * y := by
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have s0 : Nat.stirlingSecond 5 0 = 0 := by decide
  have s1 : Nat.stirlingSecond 5 1 = 1 := by decide
  have s2 : Nat.stirlingSecond 5 2 = 15 := by decide
  have s3 : Nat.stirlingSecond 5 3 = 25 := by decide
  have s4 : Nat.stirlingSecond 5 4 = 10 := by decide
  have s5 : Nat.stirlingSecond 5 5 = 1 := by decide
  rw [s0, s1, s2, s3, s4, s5]; push_cast; ring
lemma Pj_eq_6 (y : ℝ) :
    Pj 6 y = y ^ 6 - 15 * y ^ 5 + 105 * y ^ 4 - 390 * y ^ 3 + 735 * y ^ 2 - 541 * y := by
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have s0 : Nat.stirlingSecond 6 0 = 0 := by decide
  have s1 : Nat.stirlingSecond 6 1 = 1 := by decide
  have s2 : Nat.stirlingSecond 6 2 = 31 := by decide
  have s3 : Nat.stirlingSecond 6 3 = 90 := by decide
  have s4 : Nat.stirlingSecond 6 4 = 65 := by decide
  have s5 : Nat.stirlingSecond 6 5 = 15 := by decide
  have s6 : Nat.stirlingSecond 6 6 = 1 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6]; push_cast; ring

private lemma zmod7_poly_zero : (7 : (ZMod 7)[X]) = 0 := by
  have h : (7 : ZMod 7) = 0 := by decide
  rw [show (7 : (ZMod 7)[X]) = C (7 : ZMod 7) from (map_ofNat C 7).symm, h, map_zero]

private lemma zmod5_poly_zero : (5 : (ZMod 5)[X]) = 0 := by
  have h : (5 : ZMod 5) = 0 := by decide
  rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) from (map_ofNat C 5).symm, h, map_zero]

private lemma cor4_inv5 : ((5 : ZMod 7)⁻¹) = 3 := inv_eq_of_mul_eq_one_right (by decide : (5 : ZMod 7) * 3 = 1)
private lemma cor4_inv3 : ((3 : ZMod 7)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide : (3 : ZMod 7) * 5 = 1)
private lemma cor4_c0 : (3 : ZMod 7) * (-3 * 4 ^ 2 + 12 * 4 - 13) = 3 := by decide
private lemma cor4_c1 : (3 : ZMod 7) * (3 * 4 ^ 2 - 21 * 4 + 27) = 1 := by decide
private lemma cor4_c2 : (3 : ZMod 7) * (9 * 4 - 18) = 5 := by decide
private lemma cor4_c3 : (3 : ZMod 7) * 5 = 1 := by decide
private lemma cor4_no_root : ∀ r : ZMod 7, r ^ 3 + 5 * r ^ 2 + r + 3 ≠ 0 := by decide
private lemma cor4_no_quad : ∀ a b : ZMod 7, 3 = b * (5 - a) → 1 = a * (5 - a) + b * 1 → False := by decide
private lemma cor4_cop : ¬ ((4 : ZMod 7) * 5 - 0) = 0 ∧ (-(4 : ZMod 7) * 5) ^ 3 + 5 * (-(4 : ZMod 7) * 5) ^ 2 + (-(4 : ZMod 7) * 5) + 3 ≠ 0 := by decide
private lemma cor4_w0 : (4 : ZMod 7) ^ 4 - 6 * 4 ^ 3 + 15 * 4 ^ 2 - 13 * 4 = 4 := by decide
private lemma cor4_w1 : (12 : ZMod 7) * (4 ^ 3 - 3 * 4 ^ 2 + 3 * 4) = 0 := by decide
private lemma cor4_w2 : (36 : ZMod 7) * (4 ^ 2 - 4) = 5 := by decide
private lemma cor4_w3 : (36 : ZMod 7) * 4 = 4 := by decide
private lemma cor4_w4 : (12 : ZMod 7) = 5 := by decide
private lemma cor5_inv7 : ((7 : ZMod 5)⁻¹) = 3 := inv_eq_of_mul_eq_one_right (by decide : (7 : ZMod 5) * 3 = 1)
private lemma cor5_inv3 : ((3 : ZMod 5)⁻¹) = 2 := inv_eq_of_mul_eq_one_right (by decide : (3 : ZMod 5) * 2 = 1)
private lemma cor5_c0 : (3 : ZMod 5) * (75 - 82 * 4 + 30 * 4 ^ 2 - 4 * 4 ^ 3) = 3 := by decide
private lemma cor5_c1 : (3 : ZMod 5) * (-156 + 156 * 4 - 48 * 4 ^ 2 + 4 * 4 ^ 3) = 3 := by decide
private lemma cor5_c2 : (3 : ZMod 5) * (108 - 90 * 4 + 18 * 4 ^ 2) = 3 := by decide
private lemma cor5_c3 : (3 : ZMod 5) * (-36 + 20 * 4) = 2 := by decide
private lemma cor5_c4 : (3 : ZMod 5) * 7 = 1 := by decide
private lemma cor5_no_root : ∀ r : ZMod 5, r ^ 4 + 2 * r ^ 3 + 3 * r ^ 2 + 3 * r + 3 ≠ 0 := by decide
private lemma cor5_no_quad : ∀ a b : ZMod 5,
    3 = b * (3 - a * (2 - a) - b) →
    3 = a * (3 - a * (2 - a) - b) + b * (2 - a) → False := by decide
private lemma cor5_cop : (-(4 : ZMod 5) * 2) ^ 4 + 2 * (-(4 : ZMod 5) * 2) ^ 3 + 3 * (-(4 : ZMod 5) * 2) ^ 2 + 3 * (-(4 : ZMod 5) * 2) + 3 ≠ 0 := by decide
private lemma cor5_w0 : (75 * (4 : ZMod 5) - 95 * 4 ^ 2 + 45 * 4 ^ 3 - 10 * 4 ^ 4 + 4 ^ 5) = 4 := by decide
private lemma cor5_w1 : (-195 * (4 : ZMod 5) + 225 * 4 ^ 2 - 90 * 4 ^ 3 + 15 * 4 ^ 4) = 0 := by decide
private lemma cor5_w2 : (180 * (4 : ZMod 5) - 180 * 4 ^ 2 + 60 * 4 ^ 3) = 0 := by decide
private lemma cor5_w3 : (-90 * (4 : ZMod 5) + 90 * 4 ^ 2) = 0 := by decide
private lemma cor5_w4 : (60 * (4 : ZMod 5)) = 0 := by decide
private lemma cor5_w5 : (15 : ZMod 5) = 0 := by decide
private lemma cor6_inv9 : ((9 : ZMod 7)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide : (9 : ZMod 7) * 4 = 1)
private lemma cor6_c0 : (4 : ZMod 7) * (-541 + 660 * 2 - 295 * 2 ^ 2 + 60 * 2 ^ 3 - 5 * 2 ^ 4) = 3 := by decide
private lemma cor6_c1 : (4 : ZMod 7) * (1125 - 1295 * 2 + 525 * 2 ^ 2 - 90 * 2 ^ 3 + 5 * 2 ^ 4) = 1 := by decide
private lemma cor6_c2 : (4 : ZMod 7) * (-780 + 810 * 2 - 270 * 2 ^ 2 + 30 * 2 ^ 3) = 0 := by decide
private lemma cor6_c3 : (4 : ZMod 7) * (270 - 230 * 2 + 50 * 2 ^ 2) = 5 := by decide
private lemma cor6_c4 : (4 : ZMod 7) * (-60 + 35 * 2) = 5 := by decide
private lemma cor6_c5 : (4 : ZMod 7) * 9 = 1 := by decide
private lemma cor6_no_root : ∀ r : ZMod 7, r ^ 5 + 5 * r ^ 4 + 5 * r ^ 3 + r + 3 ≠ 0 := by decide
private lemma cor6_no_quad : ∀ a b : ZMod 7,
    3 = b * (-a * (5 - a * (5 - a) - b) - b * (5 - a)) →
    1 = a * (-a * (5 - a * (5 - a) - b) - b * (5 - a)) + b * (5 - a * (5 - a) - b) → False := by decide
private lemma cor6_cop : (-(2 : ZMod 7) * 5) ^ 5 + 5 * (-(2 : ZMod 7) * 5) ^ 4 + 5 * (-(2 : ZMod 7) * 5) ^ 3 + (-(2 : ZMod 7) * 5) + 3 ≠ 0 := by decide
private lemma cor6_w0 : (-541 * (2 : ZMod 7) + 735 * 2 ^ 2 - 390 * 2 ^ 3 + 105 * 2 ^ 4 - 15 * 2 ^ 5 + 2 ^ 6) = 2 := by decide
private lemma cor6_w1 : (1350 * (2 : ZMod 7) - 1710 * 2 ^ 2 + 810 * 2 ^ 3 - 180 * 2 ^ 4 + 18 * 2 ^ 5) = 1 := by decide
private lemma cor6_w2 : (-1170 * (2 : ZMod 7) + 1350 * 2 ^ 2 - 540 * 2 ^ 3 + 90 * 2 ^ 4) = 5 := by decide
private lemma cor6_w3 : (540 * (2 : ZMod 7) - 540 * 2 ^ 2 + 180 * 2 ^ 3) = 3 := by decide
private lemma cor6_w4 : (-180 * (2 : ZMod 7) + 180 * 2 ^ 2) = 3 := by decide
private lemma cor6_w5 : (90 * (2 : ZMod 7)) = 5 := by decide
private lemma cor6_w6 : (18 : ZMod 7) = 4 := by decide

/-- **Corollary `cor:degree`**, uniformity `k = 4`: for all sufficiently large
odd `q ≡ 0 (mod 7)`, `π_u^2(S_F^4)` has algebraic degree `3` over `ℚ`. -/
theorem cor_degree_4 :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 7 = 0 →
        IsIntegral ℚ (uniformTuránDensity 4 (suspension F 4)) ∧
        (minpoly ℚ (uniformTuránDensity 4 (suspension F 4))).natDegree = 3 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 4 (suspension F 4)} : Set ℝ)) = 3 := by
  obtain ⟨q0_m, hmain⟩ := thm_main 4 (by norm_num)
  refine ⟨max q0_m 7, fun F hedge hq hodd hmod => ?_⟩
  have hqm : q0_m ≤ qOf F := le_trans (le_max_left _ _) hq
  have hq7 : 7 ≤ qOf F := le_trans (le_max_right _ _) hq
  obtain ⟨xstar, hmax, hIcc, hstat, hdens, _, _⟩ := (hmain F hedge hqm).2 hodd
  rw [hdens]
  let n : ℤ := ((qOf F - 3 : ℕ) : ℤ)
  have hn_cast : (n : ℝ) = (qOf F : ℝ) - 3 := by
    dsimp [n]; rw [Int.cast_natCast, Nat.cast_sub (by omega : 3 ≤ qOf F)]; norm_num
  have hn_mod : (n : ZMod 7) = 4 := by
    have : (qOf F - 3) % 7 = 4 := by omega
    exact zmod_int_sub_three (by omega) this
  let W : ℤ[X] := C (n ^ 4 - 6 * n ^ 3 + 15 * n ^ 2 - 13 * n)
    + C (12 * (n ^ 3 - 3 * n ^ 2 + 3 * n)) * X
    + C (36 * (n ^ 2 - n)) * X ^ 2
    + C (36 * n) * X ^ 3
    + C 12 * X ^ 4
  let R : ℤ[X] := C (-3 * n ^ 2 + 12 * n - 13)
    + C (3 * n ^ 2 - 21 * n + 27) * X
    + C (9 * n - 18) * X ^ 2
    + C 5 * X ^ 3
  -- Exact polynomial identity connecting `W` to `Wk 4 (qOf F)`.
  have hW_eval : ∀ x : ℝ, Polynomial.aeval x W = Wk 4 (qOf F) x := fun x => by
    unfold Wk
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exWeight]
    rw [Pj_eq_0, Pj_eq_1, Pj_eq_2, Pj_eq_3, Pj_eq_4]
    dsimp [W]; simp only [map_add, map_mul, map_pow, map_sub, map_natCast, map_intCast, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, hn_cast]
    simp only [Nat.choose, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    norm_num; ring
  have hW_deriv : ∀ x : ℝ, deriv (Wk 4 (qOf F)) x = Polynomial.aeval x W.derivative := fun x => by
    have heq : Wk 4 (qOf F) = fun t => (W.map (Int.castRingHom ℝ)).eval t := funext fun t => by
      rw [← hW_eval t, Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [heq]
    have hpoly_d := (W.map (Int.castRingHom ℝ)).hasDerivAt x
    have : ((W.map (Int.castRingHom ℝ)).derivative).eval x = Polynomial.aeval x W.derivative := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
      simp [RingHom.ext_iff]
    rw [hpoly_d.deriv, this]
  have hR_id : C (12 * n) * R = C 12 * W - (C n + C 3 * X) * W.derivative := by
    dsimp [W, R]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, add_zero, zero_add, mul_one]
    simp only [int_C_eq_cast]
    push_cast
    ring
  have hxroot : Polynomial.aeval xstar R = 0 := by
    have hs := hstat; unfold stationaryEquation at hs
    rw [hW_deriv xstar, ← hW_eval xstar] at hs
    have h1 := congrArg (Polynomial.aeval xstar) hR_id
    simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, hn_cast] at h1
    have h12n : (12 : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt (by
      have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
      rw [hn_cast]; linarith)
    have h1' : (12 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R
        = 12 * Polynomial.aeval xstar W - ((n : ℝ) + 3 * xstar) * Polynomial.aeval xstar W.derivative := by
      simpa [eq_intCast] using h1
    rw [hn_cast] at h1'
    have h0 : (12 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R = 0 := by
      rw [hn_cast]; norm_num at hs; linarith
    exact (mul_eq_zero.mp h0).resolve_left h12n
  have hRdeg : R.natDegree = 3 := by dsimp [R]; compute_degree!
  have hRlc : R.leadingCoeff = 5 := by
    rw [Polynomial.leadingCoeff, hRdeg]
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  let f : (ZMod 7)[X] := X ^ 3 + C 5 * X ^ 2 + X + C 3
  let v : (ZMod 7)[X] := C 2 * X ^ 2 + X + C 3
  have hf_def : f = C ((R.leadingCoeff : ZMod 7)⁻¹) * R.map (Int.castRingHom (ZMod 7)) := by
    have hinv5 : ((5 : ZMod 7)⁻¹) = 3 := cor4_inv5
    rw [hRlc, show ((5 : ℤ) : ZMod 7) = 5 by norm_num, hinv5]
    dsimp [R, f]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom, Int.cast_pow, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_ofNat, hn_mod, Int.cast_one]
    trans C ((3 : ZMod 7) * (-3 * 4 ^ 2 + 12 * 4 - 13))
        + C ((3 : ZMod 7) * (3 * 4 ^ 2 - 21 * 4 + 27)) * X
        + C ((3 : ZMod 7) * (9 * 4 - 18)) * X ^ 2
        + C ((3 : ZMod 7) * 5) * X ^ 3
    · rw [cor4_c0, cor4_c1, cor4_c2, cor4_c3]; simp only [map_one, one_mul]; ring
    · simp only [map_mul, map_add, map_sub, map_pow]; ring
  have hf_deg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]; dsimp [f]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hf_irr : _root_.Irreducible f := by
    refine irreducible_of_no_root_no_quad hf_mon (by omega) (by omega) ?_ ?_
    · intro r; dsimp [f]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      exact cor4_no_root r
    · intro a b ⟨q, hq⟩
      have hq_deg : q.natDegree = 1 := by
        have hq0 : q ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hq, h0, mul_zero])
        have hg0 : (X ^ 2 + C a * X + C b : (ZMod 7)[X]) ≠ 0 := fun h0 => by
          have := congrArg (fun P => P.coeff 2) h0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
        have h1 := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hg0 hq0, hf_deg,
            show (X ^ 2 + C a * X + C b : (ZMod 7)[X]).natDegree = 2 by compute_degree!] at h1
        omega
      let q0 := q.coeff 0; let q1 := q.coeff 1
      have hq_eq : q = C q1 * X + C q0 := by
        apply poly_eq_of_deg_le (n := 1) (by omega) (by compute_degree!)
        intro i hi; rcases i with _ | _ | i
        · simp [q0]
        · simp [q1]
        · omega
      rw [hq_eq] at hq
      have hq' : f = C (b * q0) + C (a * q0 + b * q1) * X + C (q0 + a * q1) * X ^ 2 + C q1 * X ^ 3 := by
        rw [hq]; simp only [map_add, map_mul]; ring
      have c0 := congrArg (fun P => P.coeff 0) hq'
      have c1 := congrArg (fun P => P.coeff 1) hq'
      have c2 := congrArg (fun P => P.coeff 2) hq'
      have c3 := congrArg (fun P => P.coeff 3) hq'
      dsimp only [f] at c0 c1 c2 c3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_pow, Polynomial.coeff_X] at c0 c1 c2 c3
      norm_num at c0 c1 c2 c3
      have hq1 : q1 = 1 := c3.symm
      have hq0 : q0 = 5 - a := by rw [hq1, mul_one] at c2; linear_combination -c2
      rw [hq0] at c0
      rw [hq0, hq1] at c1
      exact cor4_no_quad a b c0 c1
  have hv_dvd : f ∣ (C (n : ZMod 7) + C 3 * X) ^ 4 * v - W.map (Int.castRingHom (ZMod 7)) := by
    rw [hn_mod]
    refine ⟨X ^ 3 + C 2 * X ^ 2 + C 5, ?_⟩
    dsimp [W, f, v]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom, Int.cast_pow, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_ofNat, hn_mod, Int.cast_one]
    have hW_eq :
        C ((4 : ZMod 7) ^ 4 - 6 * 4 ^ 3 + 15 * 4 ^ 2 - 13 * 4)
        + C (12 * ((4 : ZMod 7) ^ 3 - 3 * 4 ^ 2 + 3 * 4)) * X
        + C (36 * ((4 : ZMod 7) ^ 2 - 4)) * X ^ 2
        + C (36 * (4 : ZMod 7)) * X ^ 3 + C (12 : ZMod 7) * X ^ 4
        = C 4 + C 5 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 := by
      rw [cor4_w0, cor4_w1, cor4_w2, cor4_w3, cor4_w4]
      simp only [map_zero, zero_mul, add_zero]
    rw [show (C (4 ^ 4 - 6 * 4 ^ 3 + 15 * 4 ^ 2 - 13 * 4) : (ZMod 7)[X])
        + C (12 * (4 ^ 3 - 3 * 4 ^ 2 + 3 * 4)) * X
        + C (36 * (4 ^ 2 - 4)) * X ^ 2
        + C (36 * 4) * X ^ 3 + C 12 * X ^ 4
        = C 4 + C 5 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 by exact hW_eq]
    have h7 : (7 : (ZMod 7)[X]) = 0 := zmod7_poly_zero
    simp only [show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
               show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
               show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
               show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5]
    linear_combination (107 + 365 * X + 548 * X ^ 2 + 526 * X ^ 3 + 341 * X ^ 4 + 134 * X ^ 5 + 23 * X ^ 6) * h7
  let M : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![1, 0, 0], ![3, 1, 2], ![1, 3, 5]]
  let N : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![1, 6, 6], ![0, 2, 3], ![0, 2, 6]]
  have hinv : N * Mᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> decide
  have hrows : ∀ i : Fin 3, f ∣ v ^ i.val - ∑ j : Fin 3, C (M i j) * X ^ j.val := by
    intro i; fin_cases i
    · refine ⟨0, ?_⟩; simp [M, Fin.sum_univ_three]
    · refine ⟨0, ?_⟩; dsimp [v, M]; simp [Fin.sum_univ_three]; ring
    · refine ⟨C 4 * X + C 5, ?_⟩; dsimp [v, f, M]
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h7 : (7 : (ZMod 7)[X]) = 0 := zmod7_poly_zero
      simp only [map_one, one_mul,
                 show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
                 show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
                 show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
                 show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5]
      linear_combination (-1 - 2 * X - 3 * X ^ 2 - 3 * X ^ 3) * h7
  have hden : (n : ℝ) + 3 * xstar ≠ 0 := by
    have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
    rw [hn_cast]; linarith [hIcc.1, h7R]
  have hα : Gk 4 (qOf F) xstar = Polynomial.aeval xstar W / ((n : ℝ) + 3 * xstar) ^ 4 := by
    unfold Gk; rw [hW_eval, hn_cast]
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := cor4_inv3
  have hcop : ¬ f.IsRoot (-(4 : ZMod 7) * (3 : ZMod 7)⁻¹) := by
    rw [hinv3, Polynomial.IsRoot.def]; dsimp [f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; exact cor4_cop.2
  exact degree_eq_of_mod_prime (p := 7) (k := 4) (d := 3) (by norm_num) R W n xstar (Gk 4 (qOf F) xstar)
    hRdeg (by rw [hRlc]; decide) hxroot hden hα f v hf_def hf_irr
    (by rw [hn_mod]; exact hcop)
    (by decide) hv_dvd
    (lind_of_matrix_left_inv (by norm_num) f v M N hinv hrows hf_deg)

/-- **Corollary `cor:degree`**, uniformity `k = 5`: for all sufficiently large
odd `q ≡ 2 (mod 5)`, `π_u^3(S_F^5)` has algebraic degree `4` over `ℚ`. -/
theorem cor_degree_5 :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 5 = 2 →
        IsIntegral ℚ (uniformTuránDensity 5 (suspension F 5)) ∧
        (minpoly ℚ (uniformTuránDensity 5 (suspension F 5))).natDegree = 4 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 5 (suspension F 5)} : Set ℝ)) = 4 := by
  obtain ⟨q0_m, hmain⟩ := thm_main 5 (by norm_num)
  refine ⟨max q0_m 7, fun F hedge hq hodd hmod => ?_⟩
  have hqm : q0_m ≤ qOf F := le_trans (le_max_left _ _) hq
  have hq7 : 7 ≤ qOf F := le_trans (le_max_right _ _) hq
  obtain ⟨xstar, hmax, hIcc, hstat, hdens, _, _⟩ := (hmain F hedge hqm).2 hodd
  rw [hdens]
  let n : ℤ := ((qOf F - 3 : ℕ) : ℤ)
  have hn_cast : (n : ℝ) = (qOf F : ℝ) - 3 := by
    dsimp [n]; rw [Int.cast_natCast, Nat.cast_sub (by omega : 3 ≤ qOf F)]; norm_num
  have hn_mod : (n : ZMod 5) = 4 := by
    have : (qOf F - 3) % 5 = 4 := by omega
    exact zmod_int_sub_three (by omega) this
  let W : ℤ[X] := C (75 * n - 95 * n ^ 2 + 45 * n ^ 3 - 10 * n ^ 4 + n ^ 5)
    + C (-195 * n + 225 * n ^ 2 - 90 * n ^ 3 + 15 * n ^ 4) * X
    + C (180 * n - 180 * n ^ 2 + 60 * n ^ 3) * X ^ 2
    + C (-90 * n + 90 * n ^ 2) * X ^ 3
    + C (60 * n) * X ^ 4
    + C 15 * X ^ 5
  let R : ℤ[X] := C (75 - 82 * n + 30 * n ^ 2 - 4 * n ^ 3)
    + C (-156 + 156 * n - 48 * n ^ 2 + 4 * n ^ 3) * X
    + C (108 - 90 * n + 18 * n ^ 2) * X ^ 2
    + C (-36 + 20 * n) * X ^ 3
    + C 7 * X ^ 4
  have hW_eval : ∀ x : ℝ, Polynomial.aeval x W = Wk 5 (qOf F) x := fun x => by
    unfold Wk
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exWeight]
    rw [Pj_eq_0, Pj_eq_1, Pj_eq_2, Pj_eq_3, Pj_eq_4, Pj_eq_5]
    dsimp [W]; simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_natCast, map_intCast, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, hn_cast]
    simp only [Nat.choose, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    norm_num; ring
  have hW_deriv : ∀ x : ℝ, deriv (Wk 5 (qOf F)) x = Polynomial.aeval x W.derivative := fun x => by
    have heq : Wk 5 (qOf F) = fun t => (W.map (Int.castRingHom ℝ)).eval t := funext fun t => by
      rw [← hW_eval t, Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [heq]
    have hpoly_d := (W.map (Int.castRingHom ℝ)).hasDerivAt x
    have : ((W.map (Int.castRingHom ℝ)).derivative).eval x = Polynomial.aeval x W.derivative := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
      simp [RingHom.ext_iff]
    rw [hpoly_d.deriv, this]
  have hR_id : C (15 * n) * R = C 15 * W - (C n + C 3 * X) * W.derivative := by
    dsimp [W, R]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, add_zero, zero_add, mul_one]
    simp only [int_C_eq_cast]
    push_cast
    ring
  have hxroot : Polynomial.aeval xstar R = 0 := by
    have hs := hstat; unfold stationaryEquation at hs
    rw [hW_deriv xstar, ← hW_eval xstar] at hs
    have h1 := congrArg (Polynomial.aeval xstar) hR_id
    simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, hn_cast] at h1
    have h15n : (15 : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt (by
      have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
      rw [hn_cast]; linarith)
    have h1' : (15 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R
        = 15 * Polynomial.aeval xstar W - ((n : ℝ) + 3 * xstar) * Polynomial.aeval xstar W.derivative := by
      simpa [eq_intCast] using h1
    rw [hn_cast] at h1'
    have h0 : (15 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R = 0 := by
      rw [hn_cast]; norm_num at hs; linarith
    exact (mul_eq_zero.mp h0).resolve_left h15n
  have hRdeg : R.natDegree = 4 := by dsimp [R]; compute_degree!
  have hRlc : R.leadingCoeff = 7 := by
    rw [Polynomial.leadingCoeff, hRdeg]
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  let f : (ZMod 5)[X] := X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 3 * X + C 3
  let v : (ZMod 5)[X] := C 3 * X ^ 3 + C 3 * X ^ 2 + C 3 * X + C 2
  have hf_def : f = C ((R.leadingCoeff : ZMod 5)⁻¹) * R.map (Int.castRingHom (ZMod 5)) := by
    have hinv7 : ((7 : ZMod 5)⁻¹) = 3 := cor5_inv7
    rw [hRlc, show ((7 : ℤ) : ZMod 5) = 7 by norm_num, hinv7]
    dsimp [R, f]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom,
      Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hn_mod]
    trans C ((3 : ZMod 5) * (75 - 82 * 4 + 30 * 4 ^ 2 - 4 * 4 ^ 3))
        + C ((3 : ZMod 5) * (-156 + 156 * 4 - 48 * 4 ^ 2 + 4 * 4 ^ 3)) * X
        + C ((3 : ZMod 5) * (108 - 90 * 4 + 18 * 4 ^ 2)) * X ^ 2
        + C ((3 : ZMod 5) * (-36 + 20 * 4)) * X ^ 3
        + C ((3 : ZMod 5) * 7) * X ^ 4
    · rw [cor5_c0, cor5_c1, cor5_c2, cor5_c3, cor5_c4]
      simp only [map_one, one_mul]; ring
    · simp only [map_mul, map_add, map_sub, map_neg, map_pow]; ring
  have hf_deg : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]; dsimp [f]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hf_irr : _root_.Irreducible f := by
    refine irreducible_of_no_root_no_quad hf_mon (by omega) (by omega) ?_ ?_
    · intro r; dsimp [f]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      exact cor5_no_root r
    · intro a b ⟨q, hq⟩
      have hq_deg : q.natDegree = 2 := by
        have hq0 : q ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hq, h0, mul_zero])
        have hg0 : (X ^ 2 + C a * X + C b : (ZMod 5)[X]) ≠ 0 := fun h0 => by
          have := congrArg (fun P => P.coeff 2) h0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
        have h1 := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hg0 hq0, hf_deg,
            show (X ^ 2 + C a * X + C b : (ZMod 5)[X]).natDegree = 2 by compute_degree!] at h1
        omega
      let q0 := q.coeff 0; let q1 := q.coeff 1; let q2 := q.coeff 2
      have hq_eq : q = C q2 * X ^ 2 + C q1 * X + C q0 := by
        apply poly_eq_of_deg_le (n := 2) (by omega) (by compute_degree!)
        intro i hi; rcases i with _ | _ | _ | i
        · simp [q0]
        · simp [q1]
        · simp [q2]
        · omega
      rw [hq_eq] at hq
      have hq' : f = C (b * q0) + C (a * q0 + b * q1) * X + C (q0 + a * q1 + b * q2) * X ^ 2
          + C (q1 + a * q2) * X ^ 3 + C q2 * X ^ 4 := by
        rw [hq]; simp only [map_add, map_mul]; ring
      have c0 := congrArg (fun P => P.coeff 0) hq'
      have c1 := congrArg (fun P => P.coeff 1) hq'
      have c2 := congrArg (fun P => P.coeff 2) hq'
      have c3 := congrArg (fun P => P.coeff 3) hq'
      have c4 := congrArg (fun P => P.coeff 4) hq'
      dsimp only [f] at c0 c1 c2 c3 c4
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_pow, Polynomial.coeff_X] at c0 c1 c2 c3 c4
      norm_num at c0 c1 c2 c3 c4
      have hq2 : q2 = 1 := c4.symm
      have hq1 : q1 = 2 - a := by rw [hq2, mul_one] at c3; linear_combination -c3
      have hq0 : q0 = 3 - a * (2 - a) - b := by rw [hq2, mul_one, hq1] at c2; linear_combination -c2
      rw [hq0] at c0
      rw [hq0, hq1] at c1
      exact cor5_no_quad a b c0 c1
  have hv_dvd : f ∣ (C (n : ZMod 5) + C 3 * X) ^ 5 * v - W.map (Int.castRingHom (ZMod 5)) := by
    rw [hn_mod]
    refine ⟨C 4 * X ^ 4 + X ^ 3 + X + C 3, ?_⟩
    dsimp [W, f, v]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom,
      Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hn_mod]
    have hW_eq :
        C (75 * (4 : ZMod 5) - 95 * 4 ^ 2 + 45 * 4 ^ 3 - 10 * 4 ^ 4 + 4 ^ 5)
        + C (-195 * (4 : ZMod 5) + 225 * 4 ^ 2 - 90 * 4 ^ 3 + 15 * 4 ^ 4) * X
        + C (180 * (4 : ZMod 5) - 180 * 4 ^ 2 + 60 * 4 ^ 3) * X ^ 2
        + C (-90 * (4 : ZMod 5) + 90 * 4 ^ 2) * X ^ 3
        + C (60 * (4 : ZMod 5)) * X ^ 4 + C (15 : ZMod 5) * X ^ 5
        = C 4 := by
      rw [cor5_w0, cor5_w1, cor5_w2, cor5_w3, cor5_w4, cor5_w5]
      simp only [map_zero, zero_mul, add_zero]
    rw [hW_eq]
    have h5 : (5 : (ZMod 5)[X]) = 0 := zmod5_poly_zero
    simp only [show (C (2 : ZMod 5) : (ZMod 5)[X]) = 2 from map_ofNat C 2,
               show (C (3 : ZMod 5) : (ZMod 5)[X]) = 3 from map_ofNat C 3,
               show (C (4 : ZMod 5) : (ZMod 5)[X]) = 4 from map_ofNat C 4]
    linear_combination (407 + 2148 * X + 5220 * X ^ 2 + 8100 * X ^ 3 + 8996 * X ^ 4
      + 7114 * X ^ 5 + 3707 * X ^ 6 + 1116 * X ^ 7 + 145 * X ^ 8) * h5
  let M : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
    ![![1, 0, 0, 0], ![2, 3, 3, 3], ![4, 2, 4, 3], ![1, 0, 3, 2]]
  let N : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
    ![![1, 1, 4, 1], ![0, 3, 2, 2], ![0, 1, 2, 2], ![0, 4, 4, 2]]
  have hinv : N * Mᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> decide
  have hrows : ∀ i : Fin 4, f ∣ v ^ i.val - ∑ j : Fin 4, C (M i j) * X ^ j.val := by
    have h5 : (5 : (ZMod 5)[X]) = 0 := zmod5_poly_zero
    intro i; fin_cases i
    · refine ⟨0, ?_⟩; simp [M, Fin.sum_univ_four]
    · refine ⟨0, ?_⟩; dsimp [v, M]; simp [Fin.sum_univ_four]; ring
    · refine ⟨C 4 * X ^ 2, ?_⟩; dsimp [v, f, M]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul,
        show (C (2 : ZMod 5) : (ZMod 5)[X]) = 2 from map_ofNat C 2,
        show (C (3 : ZMod 5) : (ZMod 5)[X]) = 3 from map_ofNat C 3,
        show (C (4 : ZMod 5) : (ZMod 5)[X]) = 4 from map_ofNat C 4]
      linear_combination (2 * X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6) * h5
    · refine ⟨C 2 * X ^ 5 + C 2 * X ^ 4 + C 2 * X ^ 3 + C 2 * X ^ 2 + C 3 * X + C 4, ?_⟩
      dsimp [v, f, M]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul, map_zero, zero_mul,
        show (C (2 : ZMod 5) : (ZMod 5)[X]) = 2 from map_ofNat C 2,
        show (C (3 : ZMod 5) : (ZMod 5)[X]) = 3 from map_ofNat C 3,
        show (C (4 : ZMod 5) : (ZMod 5)[X]) = 4 from map_ofNat C 4]
      linear_combination (-1 + 3 * X + 12 * X ^ 2 + 28 * X ^ 3 + 43 * X ^ 4 + 49 * X ^ 5
        + 45 * X ^ 6 + 30 * X ^ 7 + 15 * X ^ 8 + 5 * X ^ 9) * h5
  have hden : (n : ℝ) + 3 * xstar ≠ 0 := by
    have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
    rw [hn_cast]; linarith [hIcc.1, h7R]
  have hα : Gk 5 (qOf F) xstar = Polynomial.aeval xstar W / ((n : ℝ) + 3 * xstar) ^ 5 := by
    unfold Gk; rw [hW_eval, hn_cast]
  have hinv3 : (3 : ZMod 5)⁻¹ = 2 := cor5_inv3
  have hcop : ¬ f.IsRoot (-(4 : ZMod 5) * (3 : ZMod 5)⁻¹) := by
    rw [hinv3, Polynomial.IsRoot.def]; dsimp [f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; exact cor5_cop
  exact degree_eq_of_mod_prime (p := 5) (k := 5) (d := 4) (by norm_num) R W n xstar (Gk 5 (qOf F) xstar)
    hRdeg (by rw [hRlc]; decide) hxroot hden hα f v hf_def hf_irr
    (by rw [hn_mod]; exact hcop)
    (by decide) hv_dvd
    (lind_of_matrix_left_inv (by norm_num) f v M N hinv hrows hf_deg)

/-- **Corollary `cor:degree`**, uniformity `k = 6`: for all sufficiently large
odd `q ≡ 5 (mod 7)`, `π_u^4(S_F^6)` has algebraic degree `5` over `ℚ`. -/
theorem cor_degree_6 :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 7 = 5 →
        IsIntegral ℚ (uniformTuránDensity 6 (suspension F 6)) ∧
        (minpoly ℚ (uniformTuránDensity 6 (suspension F 6))).natDegree = 5 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 6 (suspension F 6)} : Set ℝ)) = 5 := by
  obtain ⟨q0_m, hmain⟩ := thm_main 6 (by norm_num)
  refine ⟨max q0_m 7, fun F hedge hq hodd hmod => ?_⟩
  have hqm : q0_m ≤ qOf F := le_trans (le_max_left _ _) hq
  have hq7 : 7 ≤ qOf F := le_trans (le_max_right _ _) hq
  obtain ⟨xstar, hmax, hIcc, hstat, hdens, _, _⟩ := (hmain F hedge hqm).2 hodd
  rw [hdens]
  let n : ℤ := ((qOf F - 3 : ℕ) : ℤ)
  have hn_cast : (n : ℝ) = (qOf F : ℝ) - 3 := by
    dsimp [n]; rw [Int.cast_natCast, Nat.cast_sub (by omega : 3 ≤ qOf F)]; norm_num
  have hn_mod : (n : ZMod 7) = 2 := by
    have : (qOf F - 3) % 7 = 2 := by omega
    exact zmod_int_sub_three (by omega) this
  let W : ℤ[X] := C (-541 * n + 735 * n ^ 2 - 390 * n ^ 3 + 105 * n ^ 4 - 15 * n ^ 5 + n ^ 6)
    + C (1350 * n - 1710 * n ^ 2 + 810 * n ^ 3 - 180 * n ^ 4 + 18 * n ^ 5) * X
    + C (-1170 * n + 1350 * n ^ 2 - 540 * n ^ 3 + 90 * n ^ 4) * X ^ 2
    + C (540 * n - 540 * n ^ 2 + 180 * n ^ 3) * X ^ 3
    + C (-180 * n + 180 * n ^ 2) * X ^ 4
    + C (90 * n) * X ^ 5
    + C 18 * X ^ 6
  let R : ℤ[X] := C (-541 + 660 * n - 295 * n ^ 2 + 60 * n ^ 3 - 5 * n ^ 4)
    + C (1125 - 1295 * n + 525 * n ^ 2 - 90 * n ^ 3 + 5 * n ^ 4) * X
    + C (-780 + 810 * n - 270 * n ^ 2 + 30 * n ^ 3) * X ^ 2
    + C (270 - 230 * n + 50 * n ^ 2) * X ^ 3
    + C (-60 + 35 * n) * X ^ 4
    + C 9 * X ^ 5
  have hW_eval : ∀ x : ℝ, Polynomial.aeval x W = Wk 6 (qOf F) x := fun x => by
    unfold Wk
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exWeight]
    rw [Pj_eq_0, Pj_eq_1, Pj_eq_2, Pj_eq_3, Pj_eq_4, Pj_eq_5, Pj_eq_6]
    dsimp [W]; simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_natCast, map_intCast, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, hn_cast]
    simp only [Nat.choose, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    norm_num; ring
  have hW_deriv : ∀ x : ℝ, deriv (Wk 6 (qOf F)) x = Polynomial.aeval x W.derivative := fun x => by
    have heq : Wk 6 (qOf F) = fun t => (W.map (Int.castRingHom ℝ)).eval t := funext fun t => by
      rw [← hW_eval t, Polynomial.aeval_def, Polynomial.eval_map]; rfl
    rw [heq]
    have hpoly_d := (W.map (Int.castRingHom ℝ)).hasDerivAt x
    have : ((W.map (Int.castRingHom ℝ)).derivative).eval x = Polynomial.aeval x W.derivative := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
      simp [RingHom.ext_iff]
    rw [hpoly_d.deriv, this]
  have hR_id : C (18 * n) * R = C 18 * W - (C n + C 3 * X) * W.derivative := by
    dsimp [W, R]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, add_zero, zero_add, mul_one]
    simp only [int_C_eq_cast]
    push_cast
    ring
  have hxroot : Polynomial.aeval xstar R = 0 := by
    have hs := hstat; unfold stationaryEquation at hs
    rw [hW_deriv xstar, ← hW_eval xstar] at hs
    have h1 := congrArg (Polynomial.aeval xstar) hR_id
    simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, hn_cast] at h1
    have h18n : (18 : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt (by
      have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
      rw [hn_cast]; linarith)
    have h1' : (18 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R
        = 18 * Polynomial.aeval xstar W - ((n : ℝ) + 3 * xstar) * Polynomial.aeval xstar W.derivative := by
      simpa [eq_intCast] using h1
    rw [hn_cast] at h1'
    have h0 : (18 : ℝ) * (n : ℝ) * Polynomial.aeval xstar R = 0 := by
      rw [hn_cast]; norm_num at hs; linarith
    exact (mul_eq_zero.mp h0).resolve_left h18n
  have hRdeg : R.natDegree = 5 := by dsimp [R]; compute_degree!
  have hRlc : R.leadingCoeff = 9 := by
    rw [Polynomial.leadingCoeff, hRdeg]
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  let f : (ZMod 7)[X] := X ^ 5 + C 5 * X ^ 4 + C 5 * X ^ 3 + X + C 3
  let v : (ZMod 7)[X] := C 2 * X ^ 4 + C 2 * X ^ 3 + C 5 * X ^ 2 + C 2 * X + C 6
  have hf_def : f = C ((R.leadingCoeff : ZMod 7)⁻¹) * R.map (Int.castRingHom (ZMod 7)) := by
    have hinv9 : ((9 : ZMod 7)⁻¹) = 4 := cor6_inv9
    rw [hRlc, show ((9 : ℤ) : ZMod 7) = 9 by norm_num, hinv9]
    dsimp [R, f]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom,
      Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hn_mod]
    trans C ((4 : ZMod 7) * (-541 + 660 * 2 - 295 * 2 ^ 2 + 60 * 2 ^ 3 - 5 * 2 ^ 4))
        + C ((4 : ZMod 7) * (1125 - 1295 * 2 + 525 * 2 ^ 2 - 90 * 2 ^ 3 + 5 * 2 ^ 4)) * X
        + C ((4 : ZMod 7) * (-780 + 810 * 2 - 270 * 2 ^ 2 + 30 * 2 ^ 3)) * X ^ 2
        + C ((4 : ZMod 7) * (270 - 230 * 2 + 50 * 2 ^ 2)) * X ^ 3
        + C ((4 : ZMod 7) * (-60 + 35 * 2)) * X ^ 4
        + C ((4 : ZMod 7) * 9) * X ^ 5
    · rw [cor6_c0, cor6_c1, cor6_c2, cor6_c3, cor6_c4, cor6_c5]
      simp only [map_one, one_mul, map_zero, zero_mul, add_zero]; ring
    · simp only [map_mul, map_add, map_sub, map_neg, map_pow]; ring
  have hf_deg : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]; dsimp [f]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hf_irr : _root_.Irreducible f := by
    refine irreducible_of_no_root_no_quad hf_mon (by omega) (by omega) ?_ ?_
    · intro r; dsimp [f]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      exact cor6_no_root r
    · intro a b ⟨q, hq⟩
      have hq_deg : q.natDegree = 3 := by
        have hq0 : q ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hq, h0, mul_zero])
        have hg0 : (X ^ 2 + C a * X + C b : (ZMod 7)[X]) ≠ 0 := fun h0 => by
          have := congrArg (fun P => P.coeff 2) h0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
        have h1 := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hg0 hq0, hf_deg,
            show (X ^ 2 + C a * X + C b : (ZMod 7)[X]).natDegree = 2 by compute_degree!] at h1
        omega
      let q0 := q.coeff 0; let q1 := q.coeff 1; let q2 := q.coeff 2; let q3 := q.coeff 3
      have hq_eq : q = C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0 := by
        apply poly_eq_of_deg_le (n := 3) (by omega) (by compute_degree!)
        intro i hi; rcases i with _ | _ | _ | _ | i
        · simp [q0]
        · simp [q1]
        · simp [q2]
        · simp [q3]
        · omega
      rw [hq_eq] at hq
      have hq' : f = C (b * q0) + C (a * q0 + b * q1) * X + C (q0 + a * q1 + b * q2) * X ^ 2
          + C (q1 + a * q2 + b * q3) * X ^ 3 + C (q2 + a * q3) * X ^ 4 + C q3 * X ^ 5 := by
        rw [hq]; simp only [map_add, map_mul]; ring
      have c0 := congrArg (fun P => P.coeff 0) hq'
      have c1 := congrArg (fun P => P.coeff 1) hq'
      have c2 := congrArg (fun P => P.coeff 2) hq'
      have c3 := congrArg (fun P => P.coeff 3) hq'
      have c4 := congrArg (fun P => P.coeff 4) hq'
      have c5 := congrArg (fun P => P.coeff 5) hq'
      dsimp only [f] at c0 c1 c2 c3 c4 c5
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_pow, Polynomial.coeff_X] at c0 c1 c2 c3 c4 c5
      norm_num at c0 c1 c2 c3 c4 c5
      have hq3 : q3 = 1 := c5.symm
      have hq2 : q2 = 5 - a := by rw [hq3, mul_one] at c4; linear_combination -c4
      have hq1 : q1 = 5 - a * (5 - a) - b := by rw [hq3, mul_one, hq2] at c3; linear_combination -c3
      have hq0 : q0 = -a * (5 - a * (5 - a) - b) - b * (5 - a) := by
        rw [hq2, hq1] at c2; linear_combination -c2
      rw [hq0] at c0
      rw [hq0, hq1] at c1
      exact cor6_no_quad a b c0 c1
  have hv_dvd : f ∣ (C (n : ZMod 7) + C 3 * X) ^ 6 * v - W.map (Int.castRingHom (ZMod 7)) := by
    rw [hn_mod]
    refine ⟨C 2 * X ^ 5 + C 6, ?_⟩
    dsimp [W, f, v]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom,
      Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hn_mod]
    have hW_eq :
        C (-541 * (2 : ZMod 7) + 735 * 2 ^ 2 - 390 * 2 ^ 3 + 105 * 2 ^ 4 - 15 * 2 ^ 5 + 2 ^ 6)
        + C (1350 * (2 : ZMod 7) - 1710 * 2 ^ 2 + 810 * 2 ^ 3 - 180 * 2 ^ 4 + 18 * 2 ^ 5) * X
        + C (-1170 * (2 : ZMod 7) + 1350 * 2 ^ 2 - 540 * 2 ^ 3 + 90 * 2 ^ 4) * X ^ 2
        + C (540 * (2 : ZMod 7) - 540 * 2 ^ 2 + 180 * 2 ^ 3) * X ^ 3
        + C (-180 * (2 : ZMod 7) + 180 * 2 ^ 2) * X ^ 4
        + C (90 * (2 : ZMod 7)) * X ^ 5 + C (18 : ZMod 7) * X ^ 6
        = C 2 + X + C 5 * X ^ 2 + C 3 * X ^ 3 + C 3 * X ^ 4 + C 5 * X ^ 5 + C 4 * X ^ 6 := by
      rw [cor6_w0, cor6_w1, cor6_w2, cor6_w3, cor6_w4, cor6_w5, cor6_w6]
      simp only [map_one, one_mul]
    rw [hW_eq]
    have h7 : (7 : (ZMod 7)[X]) = 0 := zmod7_poly_zero
    simp only [show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
               show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
               show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
               show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5,
               show (C (6 : ZMod 7) : (ZMod 7)[X]) = 6 from map_ofNat C 6]
    linear_combination (52 + 511 * X + 2061 * X ^ 2 + 4745 * X ^ 3 + 7121 * X ^ 4 + 7753 * X ^ 5
      + 6780 * X ^ 6 + 4914 * X ^ 7 + 2741 * X ^ 8 + 1040 * X ^ 9 + 208 * X ^ 10) * h7
  let M : Matrix (Fin 5) (Fin 5) (ZMod 7) :=
    ![![1, 0, 0, 0, 0], ![6, 2, 5, 2, 2], ![4, 1, 1, 0, 4], ![0, 0, 3, 4, 2], ![2, 4, 5, 6, 1]]
  let N : Matrix (Fin 5) (Fin 5) (ZMod 7) :=
    ![![1, 4, 6, 6, 0], ![0, 4, 3, 3, 0], ![0, 3, 1, 4, 1], ![0, 0, 2, 6, 3], ![0, 1, 0, 1, 5]]
  have hinv : N * Mᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five] <;> decide
  have hrows : ∀ i : Fin 5, f ∣ v ^ i.val - ∑ j : Fin 5, C (M i j) * X ^ j.val := by
    have h7 : (7 : (ZMod 7)[X]) = 0 := zmod7_poly_zero
    intro i; fin_cases i
    · refine ⟨0, ?_⟩; simp [M, Fin.sum_univ_five]
    · refine ⟨0, ?_⟩; dsimp [v, M]; simp [Fin.sum_univ_five]; ring
    · refine ⟨C 4 * X ^ 3 + C 2 * X ^ 2 + X + C 6, ?_⟩; dsimp [v, f, M]
      simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul, map_zero, zero_mul,
        show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
        show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
        show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
        show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5,
        show (C (6 : ZMod 7) : (ZMod 7)[X]) = 6 from map_ofNat C 6]
      linear_combination (2 + 2 * X + 8 * X ^ 2 + 2 * X ^ 4 + X ^ 5 - X ^ 6 - 2 * X ^ 7) * h7
    · refine ⟨X ^ 7 + C 5 * X ^ 6 + C 5 * X ^ 5 + C 4 * X ^ 4 + C 4 * X ^ 3 + C 5 * X ^ 2 + C 6 * X + C 2, ?_⟩
      dsimp [v, f, M]
      simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul, map_zero, zero_mul,
        show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
        show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
        show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
        show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5,
        show (C (6 : ZMod 7) : (ZMod 7)[X]) = 6 from map_ofNat C 6]
      linear_combination (30 + 28 * X + 84 * X ^ 2 + 79 * X ^ 3 + 116 * X ^ 4 + 86 * X ^ 5
        + 90 * X ^ 6 + 55 * X ^ 7 + 40 * X ^ 8 + 14 * X ^ 9 + 7 * X ^ 10 + 2 * X ^ 11 + X ^ 12) * h7
    · refine ⟨C 2 * X ^ 11 + C 5 * X ^ 10 + C 4 * X ^ 9 + C 3 * X ^ 8 + X ^ 7 + X ^ 6
        + C 3 * X ^ 5 + C 3 * X ^ 4 + C 2 * X ^ 3 + C 2 * X ^ 2 + C 2, ?_⟩
      dsimp [v, f, M]
      simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one, one_mul,
        show (C (2 : ZMod 7) : (ZMod 7)[X]) = 2 from map_ofNat C 2,
        show (C (3 : ZMod 7) : (ZMod 7)[X]) = 3 from map_ofNat C 3,
        show (C (4 : ZMod 7) : (ZMod 7)[X]) = 4 from map_ofNat C 4,
        show (C (5 : ZMod 7) : (ZMod 7)[X]) = 5 from map_ofNat C 5,
        show (C (6 : ZMod 7) : (ZMod 7)[X]) = 6 from map_ofNat C 6]
      linear_combination (184 + 246 * X + 739 * X ^ 2 + 888 * X ^ 3 + 1470 * X ^ 4 + 1480 * X ^ 5
        + 1754 * X ^ 6 + 1471 * X ^ 7 + 1345 * X ^ 8 + 926 * X ^ 9 + 672 * X ^ 10
        + 368 * X ^ 11 + 206 * X ^ 12 + 80 * X ^ 13 + 31 * X ^ 14 + 7 * X ^ 15 + 2 * X ^ 16) * h7
  have hden : (n : ℝ) + 3 * xstar ≠ 0 := by
    have h7R : (7 : ℝ) ≤ (qOf F : ℝ) := by exact_mod_cast hq7
    rw [hn_cast]; linarith [hIcc.1, h7R]
  have hα : Gk 6 (qOf F) xstar = Polynomial.aeval xstar W / ((n : ℝ) + 3 * xstar) ^ 6 := by
    unfold Gk; rw [hW_eval, hn_cast]
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := cor4_inv3
  have hcop : ¬ f.IsRoot (-(2 : ZMod 7) * (3 : ZMod 7)⁻¹) := by
    rw [hinv3, Polynomial.IsRoot.def]; dsimp [f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; exact cor6_cop
  exact degree_eq_of_mod_prime (p := 7) (k := 6) (d := 5) (by norm_num) R W n xstar (Gk 6 (qOf F) xstar)
    hRdeg (by rw [hRlc]; decide) hxroot hden hα f v hf_def hf_irr
    (by rw [hn_mod]; exact hcop)
    (by decide) hv_dvd
    (lind_of_matrix_left_inv (by norm_num) f v M N hinv hrows hf_deg)

/-- **Corollary `cor:degree`**: for `(k, p, r) ∈ {(4, 7, 0), (5, 5, 2), (6, 7, 5)}`
and all sufficiently large odd `q ≡ r (mod p)`, the uniform Turán density
`π_u^(k-2)(S_F^(k))` has algebraic degree `k - 1` over `ℚ`. -/
theorem cor_degree :
    (∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 7 = 0 →
        IsIntegral ℚ (uniformTuránDensity 4 (suspension F 4)) ∧
        (minpoly ℚ (uniformTuránDensity 4 (suspension F 4))).natDegree = 3 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 4 (suspension F 4)} : Set ℝ)) = 3) ∧
    (∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 5 = 2 →
        IsIntegral ℚ (uniformTuránDensity 5 (suspension F 5)) ∧
        (minpoly ℚ (uniformTuránDensity 5 (suspension F 5))).natDegree = 4 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 5 (suspension F 5)} : Set ℝ)) = 4) ∧
    (∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F → Odd (qOf F) → qOf F % 7 = 5 →
        IsIntegral ℚ (uniformTuránDensity 6 (suspension F 6)) ∧
        (minpoly ℚ (uniformTuránDensity 6 (suspension F 6))).natDegree = 5 ∧
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({uniformTuránDensity 6 (suspension F 6)} : Set ℝ)) = 5) :=
  ⟨cor_degree_4, cor_degree_5, cor_degree_6⟩

end UniformTuran
