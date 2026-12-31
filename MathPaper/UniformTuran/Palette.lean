import MathPaper.UniformTuran.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Order

/-!
# Palettes, pair relations and the auxiliary digraph

Definitions from Section 2 of "Uniform Turán densities of graph suspensions".
-/

namespace UniformTuran

open Finset

/-- A `k`-palette over the colour type `γ`: a finite colour set together with
the allowed words of length `k`. -/
structure Palette (k : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] where
  allowed : Finset (Fin k → γ)

namespace Palette

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Density of a palette: `|A| / |C|^k`. -/
noncomputable def density (P : Palette k γ) : ℝ :=
  (P.allowed.card : ℝ) / (Fintype.card γ : ℝ) ^ k

end Palette

/-- `H` is colourable by the palette `P`: there is a linear order on the
vertex set and a map `φ` such that every edge `e = {v_0 < … < v_{k-1}}`
receives the word `(φ(e \ {v_i}))_{i=0}^{k-1}`. -/
def Colourable {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {k : ℕ} (P : Palette k γ) (H : Hypergraph α) : Prop :=
  ∃ o : LinearOrder α, by
    letI : LinearOrder α := o
    exact ∃ φ : Finset α → γ, ∀ e ∈ H, ∀ (he : e.card = k),
      (fun i : Fin k => φ (e.erase (e.orderEmbOfFin he i))) ∈ P.allowed

/-- A palette is admissible for `H` if it does not colour `H`. -/
def Admissible {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {k : ℕ} (P : Palette k γ) (H : Hypergraph α) : Prop :=
  ¬ Colourable P H

/-- A family of binary relations `R_{ij}` on the position pairs `i < j`. -/
abbrev PairRelations (k : ℕ) (γ : Type*) := Fin k → Fin k → Finset (γ × γ)

/-- The pair closure of a family of relations: the set of words all of whose
pairs belong to the prescribed relation. -/
def pairClosure {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (R : PairRelations k γ) : Finset (Fin k → γ) := by
  classical
  exact Finset.univ.filter (fun c => ∀ i j : Fin k, i < j → (c i, c j) ∈ R i j)
@[simp] lemma mem_pairClosure {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {R : PairRelations k γ} {c : Fin k → γ} :
    c ∈ pairClosure R ↔ ∀ i j : Fin k, i < j → (c i, c j) ∈ R i j := by
  classical
  unfold pairClosure
  simp

/-- The projection of a set of words to positions `i,j`. -/
def projectionRelation {k : ℕ} {γ : Type*} [DecidableEq γ]
    (A : Finset (Fin k → γ)) (i j : Fin k) : Finset (γ × γ) :=
  A.image (fun c => (c i, c j))

/-- The pair relations induced by the projections of a palette. -/
def projectionRelations {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) : PairRelations k γ :=
  fun i j => projectionRelation P.allowed i j

/-- The pair-closure palette of `P`: all words whose every pair belongs to
the corresponding projection of the allowed words of `P`. -/
def pairClosurePalette {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) : Palette k γ :=
  ⟨pairClosure (projectionRelations P)⟩

/-- Every allowed word of `P` belongs to its pair closure. -/
theorem allowed_subset_pairClosurePalette {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) : P.allowed ⊆ (pairClosurePalette P).allowed := by
  intro c hc
  simp only [pairClosurePalette, pairClosure, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i j _
  exact Finset.mem_image.mpr ⟨c, hc, rfl⟩

/-- Pair closure does not decrease the palette density. -/
theorem density_le_pairClosurePalette {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) : P.density ≤ (pairClosurePalette P).density := by
  unfold Palette.density
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card (allowed_subset_pairClosurePalette P)
  · exact pow_nonneg (Nat.cast_nonneg _) _

/-- A layer index `s : Fin (k-1)` viewed as a position `s : Fin k`. -/
def layerPos {k : ℕ} (hk : 0 < k) (s : Fin (k - 1)) : Fin k :=
  ⟨s.val, by have := s.isLt; omega⟩

/-- The position `s+1 : Fin k` following layer `s : Fin (k-1)`. -/
def layerSuccPos {k : ℕ} (hk : 0 < k) (s : Fin (k - 1)) : Fin k :=
  ⟨s.val + 1, by have := s.isLt; omega⟩

/-- The arcs of the auxiliary digraph on `(k-1)` layers of the colour set:
`a^s → b^t` iff `(b,a) ∈ R_{s,t+1}` when `s ≤ t`, and the reverse arc is
included when `s < t`. -/
def AuxArc {k : ℕ} {γ : Type*} [DecidableEq γ] (hk : 0 < k)
    (R : PairRelations k γ) (x y : Fin (k - 1) × γ) : Prop :=
  if x.1 ≤ y.1 then
    (y.2, x.2) ∈ R (layerPos hk x.1) (layerSuccPos hk y.1)
  else
    (x.2, y.2) ∈ R (layerPos hk y.1) (layerSuccPos hk x.1)

/-- The auxiliary digraph is loopless. -/
def AuxLoopless {k : ℕ} {γ : Type*} [DecidableEq γ] (hk : 0 < k)
    (R : PairRelations k γ) : Prop :=
  ∀ x : Fin (k - 1) × γ, ¬ AuxArc hk R x x

/-- The digraph determined by `arc` contains a (not necessarily induced)
transitive tournament on `r` vertices. -/
def HasTransitiveTournament {V : Type*} (arc : V → V → Prop) (r : ℕ) : Prop :=
  ∃ f : Fin r → V, Function.Injective f ∧ ∀ i j : Fin r, i < j → arc (f i) (f j)

/-- The auxiliary digraph is `T_r`-free. -/
def AuxTFree {k : ℕ} {γ : Type*} [DecidableEq γ] (hk : 0 < k)
    (R : PairRelations k γ) (r : ℕ) : Prop :=
  ¬ HasTransitiveTournament (AuxArc hk R) r

end UniformTuran