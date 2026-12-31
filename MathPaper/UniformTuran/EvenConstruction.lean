import MathPaper.UniformTuran.EvenLowerBound
import Mathlib.Data.Fin.Rev
import MathPaper.UniformTuran.StatementDefs

/-!
# Unconditional even lower bound

For even `q` we use `Fin.rev : Fin q → Fin q`, which is a fixed-point-free
involution (the equation `x = q - 1 - x` has no solution for even `q`).
-/

namespace UniformTuran

/-- For even `q`, `Fin.rev` is a fixed-point-free involution. -/
theorem exists_fixedPointFree_involutive_of_even {q : ℕ} (hEven : Even q) :
    ∃ p : Fin q → Fin q, Function.Involutive p ∧ ∀ x, p x ≠ x := by
  rcases hEven with ⟨m, hm⟩
  subst q
  by_cases hm0 : m = 0
  · subst m
    refine ⟨Fin.rev, Fin.rev_involutive, ?_⟩
    intro x
    exact Fin.elim0 x
  · refine ⟨Fin.rev, Fin.rev_involutive, ?_⟩
    intro x hx
    have hmpos : 0 < m := by omega
    have hval : (Fin.rev x).val = x.val := congrArg Fin.val hx
    simp [Fin.rev] at hval
    omega

/-- Unconditional lower bound for every even `q ≥ 2k`: the density of the
even construction is at least `B_k(q)`. -/
theorem even_lower_bound_unconditional {k q : ℕ} (hk : 4 ≤ k) (hEven : Even q)
    (hkq : 2 * k ≤ q) (hqpos : 0 < q)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Bk k q ≤ uniformTuránDensity k (suspension F k) := by
  obtain ⟨p, hp, hpf⟩ := exists_fixedPointFree_involutive_of_even hEven
  exact even_lower_bound hk hp hpf hkq hqpos F hcolor


/-- If `q = χ(F) - 1` and `q > 0`, then `F` is not `q`-colorable. -/
lemma not_colorable_of_qOf_eq {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) {q : ℕ} (hqpos : 0 < q) (hq : qOf F = q) :
    ¬ F.Colorable q := by
  intro hcol
  have hle : F.chromaticNumber ≤ (q : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  have hle' : (F.chromaticNumber).toNat ≤ q := ENat.toNat_le_of_le_natCast hle
  have ht : (F.chromaticNumber).toNat = q + 1 := by
    unfold qOf at hq
    omega
  omega

/-- The even lower bound in terms of the chromatic number: if `q = χ(F) - 1`
is positive and even and `q ≥ 2k`, then `B_k(q) ≤ π_u^(k-2)(S_F^(k))`. -/
theorem even_lower_bound_chromatic {k : ℕ} (hk : 4 ≤ k)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hqpos : 0 < qOf F) (hEven : Even (qOf F)) (hkq : 2 * k ≤ qOf F) :
    Bk k (qOf F) ≤ uniformTuránDensity k (suspension F k) := by
  exact even_lower_bound_unconditional hk hEven hkq hqpos F
    (not_colorable_of_qOf_eq F hqpos rfl)

end UniformTuran