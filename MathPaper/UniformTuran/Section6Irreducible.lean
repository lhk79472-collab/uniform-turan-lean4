import MathPaper.UniformTuran.Section6CubeCharge

/-!
# The obstruction for three labels

This file assembles the transposition cube analysis to prove the first
assertion of Lemma `lem:irreducible`: every irreducible coupling has charge
at least three against every system of targets.
-/

namespace UniformTuran

variable {q : ℕ}

theorem charge_ge_three_of_irreducible {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) (hI : Irreducible L) :
    3 ≤ charge L σ := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  by_cases h2 : moved.card = 2
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hset⟩
    have ham : a ∈ moved := by rw [hset]; simp
    have hbm : b ∈ moved := by rw [hset]; simp
    have ha : σ a ≠ a := (Finset.mem_filter.mp ham).2
    have hb : σ b ≠ b := (Finset.mem_filter.mp hbm).2
    have hσam : σ a ∈ moved := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h
      apply ha
      exact σ.injective h
    have hσbm : σ b ∈ moved := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h
      apply hb
      exact σ.injective h
    have hσa : σ a = b := by
      rw [hset] at hσam
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσam
      rcases hσam with h | h
      · exact (ha h).elim
      · exact h
    have hσb : σ b = a := by
      rw [hset] at hσbm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσbm
      rcases hσbm with h | h
      · exact h
      · exact (hb h).elim
    have hσ : σ = Equiv.swap a b := by
      apply Equiv.ext
      intro x
      by_cases hxa : x = a
      · subst x
        simp [hσa]
      · by_cases hxb : x = b
        · subst x
          simp [hσb]
        · have hxnot : x ∉ moved := by
            rw [hset]
            simp [hxa, hxb]
          have hxfix : σ x = x := by
            by_contra hne
            exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxfix]
    rw [hσ]
    exact charge_swap_ge_three_of_irreducible hL hab hI
  · exact charge_ge_three_of_moved_ne_two L hL hI σ (by simpa [moved] using h2)

end UniformTuran
