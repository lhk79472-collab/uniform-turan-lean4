import MathPaper.UniformTuran.Palette
import MathPaper.UniformTuran.Basic
import MathPaper.UniformTuran.Construction

/-!
# The palette theorem (external input) and lower bounds from palettes

The paper uses the palette theorem of Lin, Sun, Wang and Zhou (LSWZ,
Theorem 1.4) as its only external large theorem.  We record it here as an
explicit axiom.  Everything proved from it tracks this dependence.
-/

namespace UniformTuran

open Finset

/-- The supremum of the densities `|A| / |C|^k` of palettes that do not colour
`H`.  It is enough to consider colour sets `Fin q` with `q ≥ 1`. -/
noncomputable def paletteSup {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hypergraph α) : ℝ :=
  sSup { r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ ∃ P : Palette k (Fin q),
      ¬ Colourable P H ∧ r = P.density }

/-- **Palette theorem** (Lin--Sun--Wang--Zhou, Theorem 1.4; used as an axiom).

For every `k`-uniform hypergraph `H` with `k ≥ 3`,
`π_u^(k-2)(H) = sup { |A| / |C|^k : (C,A) does not colour H }`. -/
axiom thm_palette {k : ℕ} (hk : 3 ≤ k) {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hypergraph α) (hH : IsKUniform H k) :
    uniformTuránDensity k H = paletteSup (k := k) H

/-- Density of a palette is at most `1`. -/
lemma palette_density_le_one {k q : ℕ} (hq : 1 ≤ q) (P : Palette k (Fin q)) :
    P.density ≤ 1 := by
  unfold Palette.density
  have hqpos : (0 : ℝ) < (Fintype.card (Fin q) : ℝ) := by
    simp
    exact_mod_cast hq
  have hpos : (0 : ℝ) < (Fintype.card (Fin q) : ℝ) ^ k := pow_pos hqpos k
  rw [div_le_one hpos]
  have hcard : P.allowed.card ≤ (Fintype.card (Fin q)) ^ k := by
    calc P.allowed.card ≤ Fintype.card (Fin k → Fin q) := Finset.card_le_univ _
      _ = (Fintype.card (Fin q)) ^ k := by simp
  exact_mod_cast hcard

/-- Any admissible palette gives a lower bound on the uniform Turán density. -/
theorem palette_density_le_uniformTuránDensity {k : ℕ} (hk : 3 ≤ k)
    {α : Type*} [Fintype α] [DecidableEq α] {H : Hypergraph α} (hH : IsKUniform H k)
    {q : ℕ} (hq : 1 ≤ q) (P : Palette k (Fin q)) (hadm : Admissible P H) :
    P.density ≤ uniformTuránDensity k H := by
  rw [thm_palette hk H hH]
  refine le_csSup (α := ℝ)
    (s := { r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ ∃ P : Palette k (Fin q),
      ¬ Colourable P H ∧ r = P.density }) ?_ ?_
  · refine ⟨1, ?_⟩
    rintro r ⟨q', hq', P', hadm', rfl⟩
    exact palette_density_le_one hq' P'
  · exact ⟨q, hq, P, hadm, rfl⟩

/-- The label-map palette gives a lower bound whenever `F` is not `q`-colorable. -/
theorem labelPalette_density_le_uniformTuránDensity {k q : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q)
    (lam : ℕ → Fin q → Fin q) {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (hcolor : ¬ F.Colorable q) :
    (labelPalette k q lam).density ≤ uniformTuránDensity k (suspension F k) := by
  apply palette_density_le_uniformTuránDensity (by omega) (hq := hq)
  · exact suspension_isKUniform F k (by omega)
  · exact labelPalette_admissible hk lam F hcolor

end UniformTuran