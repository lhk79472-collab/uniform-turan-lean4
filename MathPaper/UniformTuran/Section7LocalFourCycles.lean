import MathPaper.UniformTuran.Section7LocalTriangles

/-!
# Step 5 of Lemma 8.1 (`lem:local`): Four-cycles

This file proves the four-cycle comparison bound for Lemma 8.1 (`lem:local`):
1. Enumeration of `fourCycles (m + 1)` by 4-subsets `I` and the 3 cycle types `t : Fin 3`.
2. `(ν + Δ)^⊗4` expansion of each four-cycle and `O_k((M² R + M R² + R³) R)` bound on
   all terms with `|S| ≥ 2`.
3. Exact linear term formula via `passTest`, `failCount`, and `excFrac`.
4. `StandardTemplateChain` exponent algebra: for every `a : Fin 4`,
   `passExp n u 0 a = -(σ1 + σ2)`, `passExp n u 1 a = -(σ1 - σ2)`, `passExp n u 2 a = 0`.
   This yields both diagonal equality `failCount = excFrac` on constant rows and the
   pointwise bound `excFrac ≤ failCount` for every row.
5. Consecutive-window reduction to `universalFourCost_holds` (`Section7Window.lean`),
   yielding `∑_{I, a} (failCount - excFrac) ≥ 1_{¬ const}` for `m ≥ 3`.
6. Symmetry of `excFrac` (`∑ Δ · ∑ excFrac = 0`) and the assembled theorem
   `sum_fourCycles_sub_nu0_le`.
-/

namespace UniformTuran

open Finset
open scoped Classical

local instance : DecidableRel cycle4Adj := fun _ _ => by unfold cycle4Adj; infer_instance

/-! ## Section 1: Four-cycle enumeration and 4-variable reduction -/

/-- The 3 permutations of `Fin 4` indexing the 3 distinct four-cycles on 4 labelled vertices:
- `0`: `0-1-2-3-0` (non-edge `0-2`)
- `1`: `0-1-3-2-0` (non-edge `0-3`)
- `2`: `0-2-1-3-0` (non-edge `0-1`) -/
def cycle4Order (t : Fin 3) : Fin 4 ≃ Fin 4 :=
  match t with
  | 0 => Equiv.refl (Fin 4)
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 1 2

/-- The four-cycle of type `t` on the ordered 4-tuple `u : Fin 4 ↪o Fin (m + 1)`. -/
def cycleOn4 {m : ℕ} (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) : SimpleGraph (Fin (m + 1)) :=
  let f : Fin 4 ↪ Fin (m + 1) := ⟨fun i => u (cycle4Order t i), u.injective.comp (cycle4Order t).injective⟩
  cycle4Graph.map f

/-- The finite set of 4-element subsets of `Fin (m + 1)`. -/
noncomputable def fourSets (m : ℕ) : Finset (Finset (Fin (m + 1))) :=
  (Finset.univ : Finset (Fin (m + 1))).powersetCard 4

lemma cycleOn4_adj_iff {m : ℕ} (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (i j : Fin 4) :
    (cycleOn4 u t).Adj (u i) (u j) ↔ cycle4Adj ((cycle4Order t).symm i) ((cycle4Order t).symm j) := by
  unfold cycleOn4
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have hai : cycle4Order t a = i := u.injective ha
    have hbj : cycle4Order t b = j := u.injective hb
    have ha' : a = (cycle4Order t).symm i := by rw [← hai]; simp
    have hb' : b = (cycle4Order t).symm j := by rw [← hbj]; simp
    rw [← ha', ← hb']
    exact hab
  · intro h
    refine ⟨(cycle4Order t).symm i, (cycle4Order t).symm j, h, ?_, ?_⟩ <;> simp

lemma cycleOn4_isFourCycleGraph {m : ℕ} (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) :
    IsFourCycleGraph (cycleOn4 u t) := by
  refine ⟨fun i => u (cycle4Order t i), u.injective.comp (cycle4Order t).injective, ?_, ?_⟩
  · intro i j
    rw [cycleOn4_adj_iff]
    simp
  · intro a b hab
    unfold cycleOn4 at hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, _, ha, hb⟩ := hab
    exact ⟨i, j, ha.symm, hb.symm⟩

lemma cycleOn4_support_eq {m : ℕ} (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) :
    (Finset.univ.filter (fun x : Fin (m + 1) => ∃ y, (cycleOn4 u t).Adj x y))
      = Finset.univ.image u := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y, hxy⟩
    unfold cycleOn4 at hxy
    rw [SimpleGraph.map_adj] at hxy
    obtain ⟨i, _, _, hi, _⟩ := hxy
    exact ⟨cycle4Order t i, hi⟩
  · rintro ⟨i, rfl⟩
    have hne : ∃ j : Fin 4, cycle4Adj ((cycle4Order t).symm i) ((cycle4Order t).symm j) := by
      fin_cases t <;> fin_cases i <;> decide
    obtain ⟨j, hj⟩ := hne
    exact ⟨u j, (cycleOn4_adj_iff u t i j).mpr hj⟩

lemma cycleOn4_inj_type {m : ℕ} (u : Fin 4 ↪o Fin (m + 1)) {t1 t2 : Fin 3}
    (h : cycleOn4 u t1 = cycleOn4 u t2) : t1 = t2 := by
  have h1 : ∀ j : Fin 4, (cycleOn4 u t1).Adj (u 0) (u j) ↔ (cycleOn4 u t2).Adj (u 0) (u j) :=
    fun j => by rw [h]
  simp_rw [cycleOn4_adj_iff] at h1
  fin_cases t1 <;> fin_cases t2
  all_goals try rfl
  · exfalso; have := (h1 2).mpr (by decide); exact absurd this (by decide)
  · exfalso; have := (h1 1).mp (by decide); exact absurd this (by decide)
  · exfalso; have := (h1 2).mp (by decide); exact absurd this (by decide)
  · exfalso; have := (h1 1).mp (by decide); exact absurd this (by decide)
  · exfalso; have := (h1 1).mpr (by decide); exact absurd this (by decide)
  · exfalso; have := (h1 1).mpr (by decide); exact absurd this (by decide)

theorem sum_fourCycles_eq_sum_fourSets (m : ℕ) (g : SimpleGraph (Fin (m + 1)) → ℝ) :
    (∑ C ∈ fourCycles (m + 1), g C)
      = ∑ I ∈ (fourSets m).attach, ∑ t : Fin 3,
          g (cycleOn4 (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (p : {I // I ∈ fourSets m} × Fin 3) _ =>
      cycleOn4 (p.1.val.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.prop).2) p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    exact mem_fourCycles.mpr (cycleOn4_isFourCycleGraph _ _)
  · intro p1 _ p2 _ heq
    have hsup1 := cycleOn4_support_eq
      (p1.1.val.orderEmbOfFin (Finset.mem_powersetCard.mp p1.1.prop).2) p1.2
    have hsup2 := cycleOn4_support_eq
      (p2.1.val.orderEmbOfFin (Finset.mem_powersetCard.mp p2.1.prop).2) p2.2
    have him1 : Finset.univ.image (p1.1.val.orderEmbOfFin (Finset.mem_powersetCard.mp p1.1.prop).2)
        = p1.1.val := by
      ext x; rw [Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin p1.1.val (Finset.mem_powersetCard.mp p1.1.prop).2
      rw [← Set.mem_range (f := p1.1.val.orderEmbOfFin _), hr]; rfl
    have him2 : Finset.univ.image (p2.1.val.orderEmbOfFin (Finset.mem_powersetCard.mp p2.1.prop).2)
        = p2.1.val := by
      ext x; rw [Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin p2.1.val (Finset.mem_powersetCard.mp p2.1.prop).2
      rw [← Set.mem_range (f := p2.1.val.orderEmbOfFin _), hr]; rfl
    have hIeq : p1.1.val = p2.1.val := by
      rw [← him1, ← hsup1, heq, hsup2, him2]
    have h1eq : p1.1 = p2.1 := Subtype.ext hIeq
    cases p1; cases p2
    dsimp at h1eq
    subst h1eq
    congr 1
    exact cycleOn4_inj_type _ heq
  · intro C hC
    obtain ⟨e, he, hiff, hsurj⟩ := mem_fourCycles.mp hC
    let I : Finset (Fin (m + 1)) := Finset.univ.image e
    have hIcard : I.card = 4 := by
      rw [Finset.card_image_of_injective _ he]; simp
    have hImem : I ∈ fourSets m := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
    let u := I.orderEmbOfFin hIcard
    have hrange_u : ∀ x, x ∈ I ↔ ∃ i : Fin 4, u i = x := by
      intro x
      have hr := Finset.range_orderEmbOfFin I hIcard
      change x ∈ (I : Set (Fin (m + 1))) ↔ x ∈ Set.range u
      rw [hr]
    have hex_f : ∀ i : Fin 4, ∃ a : Fin 4, e a = u i := by
      intro i
      have hmem : u i ∈ I := Finset.orderEmbOfFin_mem I hIcard i
      simpa [I] using Finset.mem_image.mp hmem
    let f : Fin 4 → Fin 4 := fun i => Classical.choose (hex_f i)
    have hf_spec : ∀ i, e (f i) = u i := fun i => Classical.choose_spec (hex_f i)
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply u.injective
      rw [← hf_spec i, ← hf_spec j, hij]
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    have hC_adj : ∀ i j : Fin 4, C.Adj (u i) (u j) ↔ cycle4Adj (f i) (f j) := by
      intro i j; rw [← hf_spec i, ← hf_spec j]; exact hiff (f i) (f j)
    let opp0 : Fin 4 := ⟨((f 0).val + 2) % 4, Nat.mod_lt _ (by omega)⟩
    obtain ⟨j0, hj0⟩ := hf_surj opp0
    have hj0_ne : j0 ≠ 0 := by
      intro h; subst h
      have := congrArg Fin.val hj0
      dsimp [opp0] at this; omega
    let t : Fin 3 := if j0 = 2 then 0 else if j0 = 3 then 1 else 2
    have htype_match : ∀ i j : Fin 4,
        cycle4Adj (f i) (f j) ↔ cycle4Adj ((cycle4Order t).symm i) ((cycle4Order t).symm j) := by
      have hne_pair : ∀ x y : Fin 4,
          cycle4Adj x y ↔ x ≠ y ∧ (x.val + y.val) % 2 = 1 := by decide
      have hpar_same : ∀ x y : Fin 4,
          (x ≠ y ∧ ¬ cycle4Adj x y) ↔ (x ≠ y ∧ (x.val + y.val) % 2 = 0) := by decide
      have hpar0 : ((f 0).val + (f j0).val) % 2 = 0 := by
        have hbad : ¬ cycle4Adj (f 0) (f j0) := by
          rw [hj0]
          dsimp [opp0]
          have hno : ∀ x : Fin 4, ¬ cycle4Adj x ⟨(x.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ := by
            decide
          exact hno (f 0)
        exact ((hpar_same (f 0) (f j0)).mp ⟨hf_inj.ne hj0_ne.symm, hbad⟩).2
      have hmem_pair : ∀ x : Fin 4, (x.val + (f 0).val) % 2 = 0 ↔ x = f 0 ∨ x = f j0 := by
        intro x
        have hne0 : f 0 ≠ f j0 := hf_inj.ne hj0_ne.symm
        revert hne0 hpar0
        generalize f 0 = a0; generalize f j0 = b0
        fin_cases a0 <;> fin_cases b0 <;> fin_cases x <;> decide
      have hpar_f : ∀ i : Fin 4, ((f i).val + (f 0).val) % 2 = 0 ↔ i = 0 ∨ i = j0 := by
        intro i
        rw [hmem_pair (f i)]
        exact ⟨fun h => h.elim (fun h0 => Or.inl (hf_inj h0)) (fun h1 => Or.inr (hf_inj h1)),
               fun h => h.elim (fun h0 => Or.inl (congrArg f h0)) (fun h1 => Or.inr (congrArg f h1))⟩
      have hpar_t : ∀ i : Fin 4,
          (((cycle4Order t).symm i).val + ((cycle4Order t).symm 0).val) % 2 = 0 ↔ i = 0 ∨ i = j0 := by
        fin_cases j0
        · exact absurd rfl hj0_ne
        · intro i; dsimp [t]; fin_cases i <;> decide
        · intro i; dsimp [t]; fin_cases i <;> decide
        · intro i; dsimp [t]; fin_cases i <;> decide
      intro i j
      rw [hne_pair (f i) (f j), hne_pair ((cycle4Order t).symm i) ((cycle4Order t).symm j)]
      have hne_iff : (f i ≠ f j) ↔ ((cycle4Order t).symm i ≠ (cycle4Order t).symm j) := by
        simp [hf_inj.eq_iff]
      rw [hne_iff]
      have hodd_iff : ((f i).val + (f j).val) % 2 = 1
          ↔ (((cycle4Order t).symm i).val + ((cycle4Order t).symm j).val) % 2 = 1 := by
        have hp : ∀ (a b c : Fin 4),
            (a.val + b.val) % 2 = 1 ↔ ¬ ((a.val + c.val) % 2 = 0 ↔ (b.val + c.val) % 2 = 0) := by
          decide
        rw [hp (f i) (f j) (f 0), hp ((cycle4Order t).symm i) ((cycle4Order t).symm j)
          ((cycle4Order t).symm 0), hpar_f i, hpar_f j, hpar_t i, hpar_t j]
      rw [hodd_iff]
    refine ⟨(⟨I, hImem⟩, t), Finset.mem_univ _, ?_⟩
    apply SimpleGraph.ext
    funext x y
    apply propext
    constructor
    · intro hxy
      unfold cycleOn4 at hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨i, j, hij, hx, hy⟩ := hxy
      subst hx; subst hy
      have h' : cycle4Adj ((cycle4Order t).symm (cycle4Order t i))
          ((cycle4Order t).symm (cycle4Order t j)) := by
        simp only [Equiv.symm_apply_apply]; exact hij
      exact (hC_adj _ _).mpr ((htype_match _ _).mpr h')
    · intro hxy
      obtain ⟨a, b, rfl, rfl⟩ := hsurj x y hxy
      obtain ⟨i, hi⟩ := (hrange_u (e a)).mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      obtain ⟨j, hj⟩ := (hrange_u (e b)).mp (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      rw [← hi, ← hj, cycleOn4_adj_iff]
      exact (htype_match i j).mp ((hC_adj i j).mp (by rwa [hi, hj]))
  · intro _ _; rfl

/-! ## Edge bad event and 4-variable reduction -/

/-- Exact formula relating `edgeGauge` to `layerAt`.
Recall: for `i < j`, `layerAt i j = j - 1` (used at vertex `i`) and `layerAt j i = i`
(used at vertex `j`), so `edgeGauge P i j = (P (layerAt j i))⁻¹ * P (layerAt i j)`. -/
lemma edgeGauge_eq_inv_mul_layerAt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    edgeGauge P i j = (P (layerAt j i hij.symm))⁻¹ * P (layerAt i j hij) := by
  by_cases hlt : i.val < j.val
  · rw [edgeGauge_of_lt P i j hlt, layerAt_of_lt hij hlt, layerAt_of_gt hij.symm hlt]
    rfl
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
    unfold edgeGauge
    rw [dite_eq_right (by omega), dite_eq_left hgt,
      layerAt_of_gt hij hgt, layerAt_of_lt hij.symm hgt]
    simp [mul_inv_rev]

/-- The row-gauge bad condition between positions `u a` and `u b` (`a ≠ b`):
`y (layerAt (u b) (u a)) = edgeGauge P (u a) (u b) (x (layerAt (u a) (u b)))`. -/
def edgeBadAt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) {a b : Fin 4} (hab : a ≠ b)
    (x y : Fin m → Fin q) : Prop :=
  y (layerAt (u b) (u a) (u.injective.ne hab.symm))
    = edgeGauge P (u a) (u b) (x (layerAt (u a) (u b) (u.injective.ne hab)))

lemma edgeBadAt_iff_perm {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) {a b : Fin 4} (hab : a ≠ b)
    (x y : Fin m → Fin q) :
    edgeBadAt P u hab x y ↔
      P (layerAt (u b) (u a) (u.injective.ne hab.symm))
          (y (layerAt (u b) (u a) (u.injective.ne hab.symm)))
        = P (layerAt (u a) (u b) (u.injective.ne hab))
          (x (layerAt (u a) (u b) (u.injective.ne hab))) := by
  unfold edgeBadAt
  rw [edgeGauge_eq_inv_mul_layerAt P (u.injective.ne hab)]
  simp only [Equiv.Perm.mul_apply]
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

lemma edgeBadAt_symm {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) {a b : Fin 4} (hab : a ≠ b)
    (x y : Fin m → Fin q) :
    edgeBadAt P u hab x y ↔ edgeBadAt P u hab.symm y x := by
  rw [edgeBadAt_iff_perm, edgeBadAt_iff_perm]
  exact eq_comm

/-- Cyclic neighbor helpers for cycle type `t` at insertion position `a`. -/
def nbr1 (t : Fin 3) (a : Fin 4) : Fin 4 :=
  cycle4Order t ((cycle4Order t).symm a + 1)

def opp (t : Fin 3) (a : Fin 4) : Fin 4 :=
  cycle4Order t ((cycle4Order t).symm a + 2)

def nbr2 (t : Fin 3) (a : Fin 4) : Fin 4 :=
  cycle4Order t ((cycle4Order t).symm a + 3)

lemma ne_nbr1 (t : Fin 3) (a : Fin 4) : a ≠ nbr1 t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma ne_nbr2 (t : Fin 3) (a : Fin 4) : a ≠ nbr2 t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma nbr1_ne_opp (t : Fin 3) (a : Fin 4) : nbr1 t a ≠ opp t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma nbr2_ne_opp (t : Fin 3) (a : Fin 4) : nbr2 t a ≠ opp t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma nbr1_ne_nbr2 (t : Fin 3) (a : Fin 4) : nbr1 t a ≠ nbr2 t a := by
  fin_cases t <;> fin_cases a <;> decide

lemma ne_opp (t : Fin 3) (a : Fin 4) : a ≠ opp t a := by
  fin_cases t <;> fin_cases a <;> decide

/-- The four-cycle bad event in 4-variable coordinates. -/
def cycleBad {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (f : Fin 4 → Fin m → Fin q) : Prop :=
  let e := cycle4Order t
  let h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  let h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  let h23 : e 2 ≠ e 3 := e.injective.ne (by decide)
  let h30 : e 3 ≠ e 0 := e.injective.ne (by decide)
  edgeBadAt P u h01 (f (e 0)) (f (e 1)) ∧
  edgeBadAt P u h12 (f (e 1)) (f (e 2)) ∧
  edgeBadAt P u h23 (f (e 2)) (f (e 3)) ∧
  edgeBadAt P u h30 (f (e 3)) (f (e 0))

lemma cycleBad_iff_from_vertex {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (a : Fin 4) (f : Fin 4 → Fin m → Fin q) :
    cycleBad P u t f ↔
      edgeBadAt P u (ne_nbr1 t a) (f a) (f (nbr1 t a)) ∧
      edgeBadAt P u (nbr1_ne_opp t a) (f (nbr1 t a)) (f (opp t a)) ∧
      edgeBadAt P u (nbr2_ne_opp t a) (f (nbr2 t a)) (f (opp t a)) ∧
      edgeBadAt P u (ne_nbr2 t a) (f a) (f (nbr2 t a)) := by
  let Q : Fin 4 → Fin 4 → Prop := fun i j =>
    ∀ (h : i ≠ j),
      P (layerAt (u j) (u i) (u.injective.ne h.symm)) (f j (layerAt (u j) (u i) (u.injective.ne h.symm)))
        = P (layerAt (u i) (u j) (u.injective.ne h)) (f i (layerAt (u i) (u j) (u.injective.ne h)))
  have hQ : ∀ i j (h : i ≠ j), Q i j ↔ edgeBadAt P u h (f i) (f j) := by
    intro i j h; rw [edgeBadAt_iff_perm]; exact ⟨fun H => H h, fun H _ => H⟩
  have hQs : ∀ i j, Q i j ↔ Q j i := by
    intro i j
    constructor <;> intro H h <;> exact (H h.symm).symm
  have hL : cycleBad P u t f ↔
      Q (cycle4Order t 0) (cycle4Order t 1) ∧ Q (cycle4Order t 1) (cycle4Order t 2) ∧
      Q (cycle4Order t 2) (cycle4Order t 3) ∧ Q (cycle4Order t 3) (cycle4Order t 0) := by
    dsimp only [cycleBad]
    rw [← hQ (cycle4Order t 0) (cycle4Order t 1) _,
        ← hQ (cycle4Order t 1) (cycle4Order t 2) _,
        ← hQ (cycle4Order t 2) (cycle4Order t 3) _,
        ← hQ (cycle4Order t 3) (cycle4Order t 0) _]
  have hR : (edgeBadAt P u (ne_nbr1 t a) (f a) (f (nbr1 t a)) ∧
      edgeBadAt P u (nbr1_ne_opp t a) (f (nbr1 t a)) (f (opp t a)) ∧
      edgeBadAt P u (nbr2_ne_opp t a) (f (nbr2 t a)) (f (opp t a)) ∧
      edgeBadAt P u (ne_nbr2 t a) (f a) (f (nbr2 t a))) ↔
      Q a (nbr1 t a) ∧ Q (nbr1 t a) (opp t a) ∧ Q (nbr2 t a) (opp t a) ∧ Q a (nbr2 t a) := by
    rw [← hQ a (nbr1 t a) _, ← hQ (nbr1 t a) (opp t a) _,
        ← hQ (nbr2 t a) (opp t a) _, ← hQ a (nbr2 t a) _]
  rw [hL, hR]
  have ha_eq : ∀ i0 : Fin 4,
      (Q (cycle4Order t 0) (cycle4Order t 1) ∧ Q (cycle4Order t 1) (cycle4Order t 2) ∧
       Q (cycle4Order t 2) (cycle4Order t 3) ∧ Q (cycle4Order t 3) (cycle4Order t 0)) ↔
      (Q (cycle4Order t i0) (cycle4Order t (i0 + 1)) ∧
       Q (cycle4Order t (i0 + 1)) (cycle4Order t (i0 + 2)) ∧
       Q (cycle4Order t (i0 + 3)) (cycle4Order t (i0 + 2)) ∧
       Q (cycle4Order t i0) (cycle4Order t (i0 + 3))) := by
    intro i0
    fin_cases i0
    · dsimp only [Fin.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      rw [hQs (cycle4Order t 3) (cycle4Order t 2), hQs (cycle4Order t 0) (cycle4Order t 3)]
    · dsimp only [Fin.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      rw [hQs (cycle4Order t 0) (cycle4Order t 3), hQs (cycle4Order t 1) (cycle4Order t 0)]
      tauto
    · rw [show (⟨2, by decide⟩ : Fin 4) + 1 = 3 from rfl,
          show (⟨2, by decide⟩ : Fin 4) + 2 = 0 from rfl,
          show (⟨2, by decide⟩ : Fin 4) + 3 = 1 from rfl]
      change (Q _ _ ∧ Q _ _ ∧ Q _ _ ∧ Q _ _) ↔
        (Q (cycle4Order t 2) (cycle4Order t 3) ∧ Q (cycle4Order t 3) (cycle4Order t 0) ∧
         Q (cycle4Order t 1) (cycle4Order t 0) ∧ Q (cycle4Order t 2) (cycle4Order t 1))
      rw [hQs (cycle4Order t 1) (cycle4Order t 0), hQs (cycle4Order t 2) (cycle4Order t 1)]
      tauto
    · rw [show (⟨3, by decide⟩ : Fin 4) + 1 = 0 from rfl,
          show (⟨3, by decide⟩ : Fin 4) + 2 = 1 from rfl,
          show (⟨3, by decide⟩ : Fin 4) + 3 = 2 from rfl]
      change (Q _ _ ∧ Q _ _ ∧ Q _ _ ∧ Q _ _) ↔
        (Q (cycle4Order t 3) (cycle4Order t 0) ∧ Q (cycle4Order t 0) (cycle4Order t 1) ∧
         Q (cycle4Order t 2) (cycle4Order t 1) ∧ Q (cycle4Order t 3) (cycle4Order t 2))
      rw [hQs (cycle4Order t 2) (cycle4Order t 1), hQs (cycle4Order t 3) (cycle4Order t 2)]
      tauto
  simpa [nbr1, opp, nbr2] using ha_eq ((cycle4Order t).symm a)

lemma rowGaugeBadProb_cycleOn4_eq {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) :
    rowGaugeBadProb P μ (cycleOn4 u t) =
      ∑ f : Fin 4 → (Fin m → Fin q),
        if cycleBad P u t f then ∏ a : Fin 4, μ (f a) else 0 := by
  let S : Finset (Fin (m + 1)) := Finset.univ.image u
  let eidx : Fin 4 ≃ S := Equiv.ofBijective
    (fun i => ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => u.injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
       exact ⟨i, Subtype.ext hi⟩⟩
  let efun : (Fin 4 → Fin m → Fin q) ≃ (S → Fin m → Fin q) :=
    eidx.arrowCongr (Equiv.refl (Fin m → Fin q))
  have hbad : ∀ C : Fin (m + 1) → Fin m → Fin q,
      rowGaugeBadEvent P (cycleOn4 u t) C ↔
        cycleBad P u t (fun i => C (u i)) := by
    intro C
    unfold rowGaugeBadEvent cycleBad
    simp only [edgeBadAt_iff_perm]
    constructor
    · intro h
      have hedge : ∀ (a b : Fin 4) (hab : a ≠ b),
          cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b) →
          P (layerAt (u b) (u a) (u.injective.ne hab.symm))
              (C (u b) (layerAt (u b) (u a) (u.injective.ne hab.symm)))
            = P (layerAt (u a) (u b) (u.injective.ne hab))
              (C (u a) (layerAt (u a) (u b) (u.injective.ne hab))) := by
        intro a b hab hadj
        have hG : (cycleOn4 u t).Adj (u a) (u b) := (cycleOn4_adj_iff u t a b).mpr hadj
        by_cases hlt : (u a).val < (u b).val
        · have hb := h (u a) (u b) hlt hG
          rw [layerAt_of_gt (u.injective.ne hab.symm) hlt,
              layerAt_of_lt (u.injective.ne hab) hlt]
          rw [hb]
          simp [edgeGauge_of_lt P (u a) (u b) hlt, gaugePerm, Equiv.Perm.mul_apply]
        · have hgt : (u b).val < (u a).val := by
            have := u.injective.ne hab; omega
          have hb := h (u b) (u a) hgt hG.symm
          rw [layerAt_of_lt (u.injective.ne hab.symm) hgt,
              layerAt_of_gt (u.injective.ne hab) hgt]
          rw [hb]
          simp [edgeGauge_of_lt P (u b) (u a) hgt, gaugePerm, Equiv.Perm.mul_apply]
      have hne01 : cycle4Order t 0 ≠ cycle4Order t 1 := (cycle4Order t).injective.ne (by decide)
      have hne12 : cycle4Order t 1 ≠ cycle4Order t 2 := (cycle4Order t).injective.ne (by decide)
      have hne23 : cycle4Order t 2 ≠ cycle4Order t 3 := (cycle4Order t).injective.ne (by decide)
      have hne30 : cycle4Order t 3 ≠ cycle4Order t 0 := (cycle4Order t).injective.ne (by decide)
      exact ⟨hedge _ _ hne01 (by simp [cycle4Adj]),
             hedge _ _ hne12 (by simp [cycle4Adj]),
             hedge _ _ hne23 (by simp [cycle4Adj]),
             hedge _ _ hne30 (by simp [cycle4Adj])⟩
    · rintro ⟨h01, h12, h23, h30⟩ x y hlt hxy
      unfold cycleOn4 at hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨i, j, hij, hx, hy⟩ := hxy
      subst hx; subst hy
      have hpair : ∀ (a b : Fin 4) (hab : a ≠ b),
          P (layerAt (u b) (u a) (u.injective.ne hab.symm))
              (C (u b) (layerAt (u b) (u a) (u.injective.ne hab.symm)))
            = P (layerAt (u a) (u b) (u.injective.ne hab))
              (C (u a) (layerAt (u a) (u b) (u.injective.ne hab))) →
          ∀ (hlt' : (u a).val < (u b).val),
          C (u b) ⟨(u a).val, by have := (u b).isLt; omega⟩
            = ((P ⟨(u a).val, by have := (u b).isLt; omega⟩)⁻¹
                * P ⟨(u b).val - 1, by have := (u b).isLt; omega⟩)
                (C (u a) ⟨(u b).val - 1, by have := (u b).isLt; omega⟩) := by
        intro a b hab heq hlt'
        rw [layerAt_of_gt (u.injective.ne hab.symm) hlt',
            layerAt_of_lt (u.injective.ne hab) hlt'] at heq
        have := congrArg (fun z => (P ⟨(u a).val, by have := (u b).isLt; omega⟩)⁻¹ z) heq
        simpa [Equiv.Perm.mul_apply] using this
      have hij' : cycle4Adj i j := hij
      fin_cases i <;> fin_cases j <;> simp [cycle4Adj] at hij'
      · exact hpair (cycle4Order t 0) (cycle4Order t 1) ((cycle4Order t).injective.ne (by decide)) h01 hlt
      · exact hpair (cycle4Order t 0) (cycle4Order t 3) ((cycle4Order t).injective.ne (by decide)) h30.symm hlt
      · exact hpair (cycle4Order t 1) (cycle4Order t 0) ((cycle4Order t).injective.ne (by decide)) h01.symm hlt
      · exact hpair (cycle4Order t 1) (cycle4Order t 2) ((cycle4Order t).injective.ne (by decide)) h12 hlt
      · exact hpair (cycle4Order t 2) (cycle4Order t 1) ((cycle4Order t).injective.ne (by decide)) h12.symm hlt
      · exact hpair (cycle4Order t 2) (cycle4Order t 3) ((cycle4Order t).injective.ne (by decide)) h23 hlt
      · exact hpair (cycle4Order t 3) (cycle4Order t 0) ((cycle4Order t).injective.ne (by decide)) h30 hlt
      · exact hpair (cycle4Order t 3) (cycle4Order t 2) ((cycle4Order t).injective.ne (by decide)) h23.symm hlt
  unfold rowGaugeBadProb
  rw [eventProb_indep_outside_finset S μ hμ.2 _
    (fun g => cycleBad P u t (fun i => g (eidx i)))
    (fun C => hbad C)]
  symm
  refine Fintype.sum_equiv efun _ _ ?_
  intro f
  have hfe : ∀ i : Fin 4, efun f (eidx i) = f i := fun i => by simp [efun]
  simp_rw [hfe]
  split_ifs
  · exact Fintype.prod_equiv eidx (fun i => μ (f i)) (fun s => μ (efun f s))
      (fun i => by simp [efun])
  · rfl

/-! ## Helper for `constantRowLaw` -/

lemma constantRowLaw_eq_of_const {m q : ℕ} (hm : 0 < m) (w : Fin q → ℝ)
    {y : Fin m → Fin q} {x : Fin q} (hy : ∀ s : Fin m, y s = x) :
    constantRowLaw (m := m) w y = w x := by
  have hiff : ∀ c : Fin q, (∀ s : Fin m, y s = c) ↔ c = x := fun c =>
    ⟨fun hc => (hc ⟨0, hm⟩).symm.trans (hy ⟨0, hm⟩),
     fun hc s => (hy s).trans hc.symm⟩
  unfold constantRowLaw
  simp_rw [hiff]
  simp

lemma constantRowLaw_eq_zero_of_not_const {m q : ℕ} (w : Fin q → ℝ)
    {y : Fin m → Fin q} (hy : ¬ LabelRowIsConstant y) :
    constantRowLaw (m := m) w y = 0 := by
  unfold constantRowLaw
  apply Finset.sum_eq_zero; intro c _
  simp only [ite_eq_right_iff]
  intro hall
  exact absurd ⟨c, hall⟩ hy

lemma sum_constantRowLaw_mul {m q : ℕ} (hm : 0 < m) (w : Fin q → ℝ)
    (g : (Fin m → Fin q) → ℝ) :
    (∑ y : Fin m → Fin q, constantRowLaw (m := m) w y * g y)
      = ∑ x : Fin q, w x * g (fun _ => x) := by
  have hrew : (∑ y : Fin m → Fin q, constantRowLaw (m := m) w y * g y)
      = ∑ y : Fin m → Fin q,
          if LabelRowIsConstant y then w (y ⟨0, hm⟩) * g y else 0 := by
    apply Finset.sum_congr rfl; intro y _
    by_cases hc : LabelRowIsConstant y
    · obtain ⟨x, hx⟩ := hc
      rw [if_pos ⟨x, hx⟩, constantRowLaw_eq_of_const hm w hx, hx ⟨0, hm⟩]
    · rw [if_neg hc, constantRowLaw_eq_zero_of_not_const w hc, zero_mul]
  rw [hrew, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (x : Fin q) _ => (fun _ : Fin m => x)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, fun _ => rfl⟩
  · intro x1 _ x2 _ h; exact congrFun h ⟨0, hm⟩
  · intro y hy
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨x, Finset.mem_univ _, funext (fun s => (hx s).symm)⟩
  · intro _ _; rfl

/-! ## Section 2: `(ν + Δ)^⊗4` expansion and higher-order terms (`|S| ≥ 2`) -/

noncomputable def subsetTerm {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3)
    (μ ν : (Fin m → Fin q) → ℝ) (S : Finset (Fin 4)) : ℝ :=
  ∑ f : Fin 4 → (Fin m → Fin q),
    if cycleBad P u t f then
      (∏ a ∈ S, (μ (f a) - ν (f a))) * (∏ a ∈ Finset.univ \ S, ν (f a))
    else 0

lemma rowGaugeBadProb_cycleOn4_sub_eq {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν)
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) :
    rowGaugeBadProb P μ (cycleOn4 u t) - rowGaugeBadProb P ν (cycleOn4 u t)
      = (∑ a : Fin 4, subsetTerm P u t μ ν {a})
        + (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card),
            subsetTerm P u t μ ν S) := by
  rw [rowGaugeBadProb_cycleOn4_eq P hμ u t, rowGaugeBadProb_cycleOn4_eq P hν u t]
  have hmu_eq : ∀ f : Fin 4 → (Fin m → Fin q),
      (∏ a : Fin 4, μ (f a))
        = ∑ S : Finset (Fin 4),
            (∏ a ∈ S, (μ (f a) - ν (f a))) * (∏ a ∈ Finset.univ \ S, ν (f a)) := by
    intro f
    have hsplit : ∀ a : Fin 4, μ (f a) = (μ (f a) - ν (f a)) + ν (f a) := fun a => by ring
    rw [Finset.prod_congr rfl (fun a _ => hsplit a)]
    exact Finset.prod_add (fun a => μ (f a) - ν (f a)) (fun a => ν (f a)) Finset.univ
  have hexp : (∑ f : Fin 4 → (Fin m → Fin q),
        if cycleBad P u t f then ∏ a : Fin 4, μ (f a) else 0)
      = ∑ S : Finset (Fin 4), subsetTerm P u t μ ν S := by
    calc
      (∑ f : Fin 4 → (Fin m → Fin q),
            if cycleBad P u t f then ∏ a : Fin 4, μ (f a) else 0)
          = ∑ f : Fin 4 → (Fin m → Fin q), ∑ S : Finset (Fin 4),
              if cycleBad P u t f then
                (∏ a ∈ S, (μ (f a) - ν (f a))) * (∏ a ∈ Finset.univ \ S, ν (f a))
              else 0 := by
            apply Finset.sum_congr rfl; intro f _
            by_cases hb : cycleBad P u t f
            · rw [if_pos hb, hmu_eq f]
              apply Finset.sum_congr rfl; intro S _; rw [if_pos hb]
            · simp [hb]
      _ = ∑ S : Finset (Fin 4), subsetTerm P u t μ ν S := by
            rw [Finset.sum_comm]; rfl
  rw [hexp]
  have hS0 : subsetTerm P u t μ ν ∅
      = ∑ f : Fin 4 → (Fin m → Fin q),
          if cycleBad P u t f then ∏ a : Fin 4, ν (f a) else 0 := by
    unfold subsetTerm; simp
  have hpart : (Finset.univ : Finset (Finset (Fin 4)))
      = {∅} ∪ (Finset.univ.image (fun a : Fin 4 => ({a} : Finset (Fin 4))))
        ∪ Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card) := by
    ext S
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, true_and]
    by_cases h0 : S.card = 0
    · left; left; exact Finset.card_eq_zero.mp h0
    by_cases h1 : S.card = 1
    · left; right
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      exact ⟨a, ha.symm⟩
    · right; omega
  have hD01 : Disjoint ({∅} : Finset (Finset (Fin 4)))
      (Finset.univ.image (fun a : Fin 4 => ({a} : Finset (Fin 4)))) := by
    refine Finset.disjoint_left.mpr fun S h0 h1 => ?_
    rw [Finset.mem_singleton] at h0
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
    exact Finset.singleton_ne_empty a (ha.trans h0)
  have hD01_2 : Disjoint
      (({∅} : Finset (Finset (Fin 4))) ∪ Finset.univ.image (fun a : Fin 4 => ({a} : Finset (Fin 4))))
      (Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card)) := by
    refine Finset.disjoint_left.mpr fun S hL hR => ?_
    have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hR).2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hL
    rcases hL with rfl | ⟨a, rfl⟩ <;> simp at h2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hD01_2, Finset.sum_union hD01, Finset.sum_singleton, hS0]
  rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  ring

lemma exists_cycle4_neighbor_in_S (t : Fin 3) (S : Finset (Fin 4)) (hS : 2 ≤ S.card)
    (b : Fin 4) (hb : b ∉ S) :
    ∃ a ∈ S, cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b) := by
  have hne : (Finset.univ.filter (fun a : Fin 4 =>
      cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b))).card = 2 := by
    fin_cases t <;> fin_cases b <;> decide
  by_contra hnone
  push Not at hnone
  let N := Finset.univ.filter (fun a : Fin 4 =>
    cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b))
  have hdisj : Disjoint S N := Finset.disjoint_left.mpr fun a ha hN =>
    hnone a ha (Finset.mem_filter.mp hN).2
  have hb_not_N : b ∉ N := by
    intro h
    have ht := (Finset.mem_filter.mp h).2
    fin_cases t <;> fin_cases b <;> exact absurd ht (by decide)
  have hcard : (S ∪ N).card + 1 ≤ (Finset.univ : Finset (Fin 4)).card := by
    have hsub : insert b (S ∪ N) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hb, hb_not_N])] at h1
    exact h1
  rw [Finset.card_union_of_disjoint hdisj, hne, Finset.card_univ, Fintype.card_fin] at hcard
  omega

lemma cycle4Adj_ne {t : Fin 3} {a b : Fin 4}
    (hadj : cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b)) : a ≠ b := by
  intro h; subst h; fin_cases t <;> fin_cases a <;> exact absurd hadj (by decide)

lemma cycleBad_implies_edgeBadAt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (f : Fin 4 → Fin m → Fin q)
    (hbad : cycleBad P u t f) {a b : Fin 4}
    (hadj : cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b)) :
    edgeBadAt P u (cycle4Adj_ne hadj) (f a) (f b) := by
  have h4 := (cycleBad_iff_from_vertex P u t a f).mp hbad
  have hbor : b = nbr1 t a ∨ b = nbr2 t a := by
    fin_cases t <;> fin_cases a <;> fin_cases b <;>
      first | (left; decide) | (right; decide) | (exfalso; exact absurd hadj (by decide))
  rcases hbor with hb | hb
  · subst hb; exact h4.1
  · subst hb; exact h4.2.2.2

lemma sum_constantRowLaw_edgeBadAt {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (u : Fin 4 ↪o Fin (m + 1))
    {a b : Fin 4} (hab : a ≠ b) (w : Fin q → ℝ) (x : Fin m → Fin q) :
    (∑ y : Fin m → Fin q,
        if edgeBadAt P u hab x y then constantRowLaw (m := m) w y else 0)
      = w (edgeGauge P (u a) (u b) (x (layerAt (u a) (u b) (u.injective.ne hab)))) := by
  let c0 : Fin q := edgeGauge P (u a) (u b) (x (layerAt (u a) (u b) (u.injective.ne hab)))
  have hrew : (∑ y : Fin m → Fin q,
        if edgeBadAt P u hab x y then constantRowLaw (m := m) w y else 0)
      = ∑ y : Fin m → Fin q, constantRowLaw (m := m) w y *
          (if edgeBadAt P u hab x y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
  rw [hrew, sum_constantRowLaw_mul hm w]
  have hsimp : (∑ c : Fin q, w c * if edgeBadAt P u hab x (fun _ => c) then (1 : ℝ) else 0)
      = ∑ c : Fin q, if c = c0 then w c else 0 := by
    apply Finset.sum_congr rfl; intro c _
    by_cases hc : c = c0
    · subst hc; simp [edgeBadAt, c0]
    · simp [edgeBadAt, c0, hc]
  rw [hsimp, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rfl

theorem abs_subsetTerm_ge_two_le {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3)
    (μ : (Fin m → Fin q) → ℝ) (w : Fin q → ℝ)
    {M R : ℝ} (hM0 : 0 ≤ M)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M)
    (hL1 : ∑ x : Fin m → Fin q, |μ x - constantRowLaw (m := m) w x| ≤ 2 * R)
    {S : Finset (Fin 4)} (hS : 2 ≤ S.card) :
    |subsetTerm P u t μ (constantRowLaw (m := m) w) S|
      ≤ M ^ (4 - S.card) * (2 * R) ^ S.card := by
  let ν := constantRowLaw (m := m) w
  let Δ := fun x => μ x - ν x
  have hν0 : ∀ x, 0 ≤ ν x := constantRowLaw_nonneg hw0
  let Sc := {i : Fin 4 // i ∉ S}
  have hnbr : ∀ b : Sc, ∃ a ∈ S, cycle4Adj ((cycle4Order t).symm a) ((cycle4Order t).symm b.1) :=
    fun b => exists_cycle4_neighbor_in_S t S hS b.1 b.2
  let nbr : Sc → S := fun b => ⟨Classical.choose (hnbr b), (Classical.choose_spec (hnbr b)).1⟩
  have hnbr_adj : ∀ b : Sc, cycle4Adj ((cycle4Order t).symm (nbr b).1) ((cycle4Order t).symm b.1) :=
    fun b => (Classical.choose_spec (hnbr b)).2
  have hnbr_ne : ∀ b : Sc, (nbr b).1 ≠ b.1 := fun b h => b.2 (h ▸ (nbr b).2)
  have hSc_card : Fintype.card Sc = 4 - S.card := by
    change Fintype.card {i : Fin 4 // i ∉ S} = 4 - S.card
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hstep1 : |subsetTerm P u t μ ν S|
      ≤ ∑ f : Fin 4 → (Fin m → Fin q),
          if cycleBad P u t f then (∏ a ∈ S, |Δ (f a)|) * (∏ a ∈ Finset.univ \ S, ν (f a)) else 0 := by
    unfold subsetTerm
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum; intro f _
    split_ifs
    · rw [abs_mul, Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg (fun a _ => hν0 _))]
    · simp
  have hstep2 : (∑ f : Fin 4 → (Fin m → Fin q),
          if cycleBad P u t f then (∏ a ∈ S, |Δ (f a)|) * (∏ a ∈ Finset.univ \ S, ν (f a)) else 0)
      ≤ ∑ f : Fin 4 → (Fin m → Fin q),
          (∏ a ∈ S, |Δ (f a)|) *
            (∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (f (nbr b).1) (f b.1) then ν (f b.1) else 0) := by
    apply Finset.sum_le_sum; intro f _
    have hD0 : 0 ≤ ∏ a ∈ S, |Δ (f a)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hprod_eq : (∏ a ∈ Finset.univ \ S, ν (f a)) = ∏ b : Sc, ν (f b.1) := by
      refine Finset.prod_bij (fun (a : Fin 4) ha => ⟨a, (Finset.mem_sdiff.mp ha).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro b _; exact ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      · intro _ _; rfl
    by_cases hb : cycleBad P u t f
    · rw [if_pos hb, hprod_eq]
      apply le_of_eq; congr 1
      apply Finset.prod_congr rfl; intro b _
      rw [if_pos (cycleBad_implies_edgeBadAt P u t f hb (hnbr_adj b))]
    · rw [if_neg hb]
      exact mul_nonneg hD0 (Finset.prod_nonneg (fun b _ => by split_ifs; exact hν0 _; exact le_rfl))
  have hsplit : (∑ f : Fin 4 → (Fin m → Fin q),
          (∏ a ∈ S, |Δ (f a)|) *
            (∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (f (nbr b).1) (f b.1) then ν (f b.1) else 0))
      = ∑ fS : S → (Fin m → Fin q),
          (∏ a : S, |Δ (fS a)|) *
            (∑ fSc : Sc → (Fin m → Fin q),
              ∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) (fSc b) then ν (fSc b) else 0) := by
    rw [Fintype.sum_equiv (splitFinsetEquiv S) _
      (fun p => (∏ a : S, |Δ (p.1 a)|) *
        (∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (p.1 (nbr b)) (p.2 b) then ν (p.2 b) else 0))]
    · simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro fS _
      rw [← Finset.mul_sum]
    · intro f
      congr 1
      refine Finset.prod_bij (fun (a : Fin 4) ha => ⟨a, ha⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro a _; exact ⟨a.1, a.2, rfl⟩
      · intro _ _; simp [splitFinsetEquiv]
  have hinner_le : ∀ fS : S → (Fin m → Fin q),
      (∑ fSc : Sc → (Fin m → Fin q),
        ∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) (fSc b) then ν (fSc b) else 0)
        ≤ M ^ (4 - S.card) := by
    intro fS
    have hsc : ∀ b : Sc, b ∈ Finset.univ := fun _ => Finset.mem_univ _
    have hp := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
      (g := fun (b : Sc) (y : Fin m → Fin q) =>
        if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) y then ν y else 0)
    rw [Fintype.piFinset_univ] at hp
    calc
      (∑ fSc : Sc → (Fin m → Fin q),
            ∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) (fSc b) then ν (fSc b) else 0)
          = ∏ b : Sc, ∑ y : Fin m → Fin q,
              if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) y then ν y else 0 := hp
      _ ≤ ∏ _b : Sc, M := by
            have hle : ∀ (T : Finset Sc),
                ∏ b ∈ T, (∑ y : Fin m → Fin q,
                  if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) y then ν y else 0)
                  ≤ ∏ _b ∈ T, M := fun T => by
              induction T using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul
                    (by rw [sum_constantRowLaw_edgeBadAt hm P u (hnbr_ne a) w (fS (nbr a))]; exact hwM _)
                    ih
                    (Finset.prod_nonneg (fun b _ =>
                      Finset.sum_nonneg (fun y _ => by split_ifs; exact hν0 y; exact le_rfl)))
                    hM0
            exact hle Finset.univ
      _ = M ^ (4 - S.card) := by rw [Finset.prod_const, Finset.card_univ, hSc_card]
  have houter_le : (∑ fS : S → (Fin m → Fin q), ∏ a : S, |Δ (fS a)|) ≤ (2 * R) ^ S.card := by
    have hp := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
      (g := fun (_ : S) (x : Fin m → Fin q) => |Δ x|)
    rw [Fintype.piFinset_univ] at hp
    rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact (by
      have ha0 : 0 ≤ ∑ x : Fin m → Fin q, |Δ x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      induction S.card with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul ih hL1 ha0 (pow_nonneg (le_trans ha0 hL1) k))
  calc
    |subsetTerm P u t μ ν S|
        ≤ ∑ fS : S → (Fin m → Fin q),
            (∏ a : S, |Δ (fS a)|) *
              (∑ fSc : Sc → (Fin m → Fin q),
                ∏ b : Sc, if edgeBadAt P u (hnbr_ne b) (fS (nbr b)) (fSc b) then ν (fSc b) else 0) :=
          le_trans hstep1 (le_trans hstep2 (le_of_eq hsplit))
    _ ≤ ∑ fS : S → (Fin m → Fin q), (∏ a : S, |Δ (fS a)|) * M ^ (4 - S.card) := by
          apply Finset.sum_le_sum; intro fS _
          exact mul_le_mul_of_nonneg_left (hinner_le fS)
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = (∑ fS : S → (Fin m → Fin q), ∏ a : S, |Δ (fS a)|) * M ^ (4 - S.card) := by
          rw [← Finset.sum_mul]
    _ ≤ (2 * R) ^ S.card * M ^ (4 - S.card) :=
          mul_le_mul_of_nonneg_right houter_le (pow_nonneg hM0 _)
    _ = M ^ (4 - S.card) * (2 * R) ^ S.card := mul_comm _ _

theorem abs_sum_highTerms_cycleOn4_le {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3)
    (μ : (Fin m → Fin q) → ℝ) (w : Fin q → ℝ)
    {M R : ℝ} (hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M)
    (hL1 : ∑ x : Fin m → Fin q, |μ x - constantRowLaw (m := m) w x| ≤ 2 * R) :
    |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card),
        subsetTerm P u t μ (constantRowLaw (m := m) w) S|
      ≤ (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R := by
  let Hi := Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card)
  have hcard : (Hi.card : ℝ) ≤ 16 := by
    have h1 : Hi.card ≤ (Finset.univ : Finset (Finset (Fin 4))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.univ : Finset (Finset (Fin 4))).card = 16 := by decide
    exact_mod_cast (h1.trans_eq h2)
  have hbound : ∀ S ∈ Hi,
      |subsetTerm P u t μ (constantRowLaw (m := m) w) S|
        ≤ 4 * M ^ 2 * R ^ 2 + 8 * M * R ^ 3 + 16 * R ^ 4 := by
    intro S hS
    have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    have h4 : S.card ≤ 4 := by have := Finset.card_le_univ S; simpa using this
    have hb := abs_subsetTerm_ge_two_le hm P u t μ w hM0 hw0 hwM hL1 h2
    have hcases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with hc | hc | hc <;> rw [hc] at hb <;> norm_num at hb
    · nlinarith [show 0 ≤ M * R ^ 3 by positivity, show 0 ≤ R ^ 4 by positivity]
    · nlinarith [show 0 ≤ M ^ 2 * R ^ 2 by positivity, show 0 ≤ R ^ 4 by positivity]
    · nlinarith [show 0 ≤ M ^ 2 * R ^ 2 by positivity, show 0 ≤ M * R ^ 3 by positivity]
  calc
    |∑ S ∈ Hi, subsetTerm P u t μ (constantRowLaw (m := m) w) S|
        ≤ ∑ S ∈ Hi, |subsetTerm P u t μ (constantRowLaw (m := m) w) S| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Hi, (4 * M ^ 2 * R ^ 2 + 8 * M * R ^ 3 + 16 * R ^ 4) :=
          Finset.sum_le_sum hbound
    _ = (Hi.card : ℝ) * (4 * M ^ 2 * R ^ 2 + 8 * M * R ^ 3 + 16 * R ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * (4 * M ^ 2 * R ^ 2 + 8 * M * R ^ 3 + 16 * R ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R := by ring

/-! ## Section 3: Linear terms, `passTest`, `failCount`, and `excFrac` -/

/-- Whether inserting row `z` at position `a` passes the fourth-edge consistency test
for four-cycle type `t` on ordered 4-set `u`. -/
def passTest {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (a : Fin 4)
    (z : Fin m → Fin q) : Prop :=
  edgeGauge P (u (nbr1 t a)) (u (opp t a))
      (edgeGauge P (u a) (u (nbr1 t a))
        (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a)))))
    = edgeGauge P (u (nbr2 t a)) (u (opp t a))
      (edgeGauge P (u a) (u (nbr2 t a))
        (z (layerAt (u a) (u (nbr2 t a)) (u.injective.ne (ne_nbr2 t a)))))

/-- Number of failed cycle tests (out of 3) at insertion position `a` of `u`. -/
noncomputable def failCount {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4) (z : Fin m → Fin q) : ℝ :=
  ∑ t : Fin 3, if passTest P u t a z then (0 : ℝ) else 1

/-- Fraction of the 3 entries of `z` used at insertion position `a` that lie in `E`. -/
noncomputable def excFrac {m q : ℕ} (E : Finset (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4) (z : Fin m → Fin q) : ℝ :=
  (∑ b ∈ (Finset.univ.erase a).attach,
    if z (layerAt (u a) (u b.val) (u.injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∈ E
    then (1 : ℝ) else 0) / 3

lemma subsetTerm_singleton_eq {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (a : Fin 4)
    (μ : (Fin m → Fin q) → ℝ) (w : Fin q → ℝ) :
    subsetTerm P u t μ (constantRowLaw (m := m) w) {a} =
      ∑ z : Fin m → Fin q, (μ z - constantRowLaw (m := m) w z) *
        (if passTest P u t a z then
           w (edgeGauge P (u a) (u (nbr1 t a))
                (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a))))) *
           w (edgeGauge P (u (nbr1 t a)) (u (opp t a))
                (edgeGauge P (u a) (u (nbr1 t a))
                  (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a)))))) *
           w (edgeGauge P (u a) (u (nbr2 t a))
                (z (layerAt (u a) (u (nbr2 t a)) (u.injective.ne (ne_nbr2 t a)))))
         else 0) := by
  let ν := constantRowLaw (m := m) w
  let Δ := fun x => μ x - ν x
  let b1 := nbr1 t a
  let c := opp t a
  let b2 := nbr2 t a
  have h01 : a ≠ b1 := ne_nbr1 t a
  have h02 : a ≠ b2 := ne_nbr2 t a
  have h0c : a ≠ c := ne_opp t a
  have h1c : b1 ≠ c := nbr1_ne_opp t a
  have h2c : b2 ≠ c := nbr2_ne_opp t a
  have h12 : b1 ≠ b2 := nbr1_ne_nbr2 t a
  have hcov : ∀ i : Fin 4, i = a ∨ i = b1 ∨ i = c ∨ i = b2 := fun i => by
    fin_cases t <;> fin_cases a <;> fin_cases i <;> decide
  let e4 : (Fin 4 → (Fin m → Fin q)) ≃
      (Fin m → Fin q) × ((Fin m → Fin q) × ((Fin m → Fin q) × (Fin m → Fin q))) :=
    { toFun := fun f => (f a, (f b1, (f c, f b2)))
      invFun := fun p i =>
        if i = a then p.1 else if i = b1 then p.2.1 else if i = c then p.2.2.1 else p.2.2.2
      left_inv := fun f => by
        funext i
        rcases hcov i with rfl | rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h0c.symm, h1c.symm]
        · simp [h02.symm, h12.symm, h2c]
      right_inv := fun ⟨_, _, _, _⟩ => by
        simp [h01.symm, h0c.symm, h1c.symm, h02.symm, h12.symm, h2c] }
  unfold subsetTerm
  rw [Fintype.sum_equiv e4 _ (fun p =>
    if edgeBadAt P u h01 p.1 p.2.1 ∧ edgeBadAt P u h1c p.2.1 p.2.2.1 ∧
       edgeBadAt P u h2c p.2.2.2 p.2.2.1 ∧ edgeBadAt P u h02 p.1 p.2.2.2
    then Δ p.1 * (ν p.2.1 * ν p.2.2.1 * ν p.2.2.2) else 0)]
  · simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    have hinner : (∑ y1 : Fin m → Fin q, ∑ yc : Fin m → Fin q, ∑ y2 : Fin m → Fin q,
          if edgeBadAt P u h01 z y1 ∧ edgeBadAt P u h1c y1 yc ∧
             edgeBadAt P u h2c y2 yc ∧ edgeBadAt P u h02 z y2
          then Δ z * (ν y1 * ν yc * ν y2) else 0)
        = Δ z * (∑ y1 : Fin m → Fin q, ν y1 * ∑ yc : Fin m → Fin q, ν yc *
            ∑ y2 : Fin m → Fin q, ν y2 *
              if edgeBadAt P u h01 z y1 ∧ edgeBadAt P u h1c y1 yc ∧
                 edgeBadAt P u h2c y2 yc ∧ edgeBadAt P u h02 z y2
              then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro yc _
      apply Finset.sum_congr rfl; intro y2 _
      split_ifs <;> ring
    simp_rw [hinner]
    congr 1
    have hconst3 : ∀ (g : (Fin m → Fin q) → (Fin m → Fin q) → (Fin m → Fin q) → ℝ),
        (∑ y1 : Fin m → Fin q, ν y1 * ∑ yc : Fin m → Fin q, ν yc *
          ∑ y2 : Fin m → Fin q, ν y2 * g y1 yc y2)
        = ∑ x1 : Fin q, w x1 * ∑ xc : Fin q, w xc *
          ∑ x2 : Fin q, w x2 * g (fun _ => x1) (fun _ => xc) (fun _ => x2) := by
      intro g
      calc
        _ = ∑ y1 : Fin m → Fin q, ν y1 * ∑ yc : Fin m → Fin q, ν yc *
              ∑ x2 : Fin q, w x2 * g y1 yc (fun _ => x2) := by
            apply Finset.sum_congr rfl; intro y1 _; congr 1
            apply Finset.sum_congr rfl; intro yc _; congr 1
            exact sum_constantRowLaw_mul hm w (fun y2 => g y1 yc y2)
        _ = ∑ y1 : Fin m → Fin q, ν y1 * ∑ xc : Fin q, w xc *
              ∑ x2 : Fin q, w x2 * g y1 (fun _ => xc) (fun _ => x2) := by
            apply Finset.sum_congr rfl; intro y1 _; congr 1
            exact sum_constantRowLaw_mul hm w (fun yc => ∑ x2 : Fin q, w x2 * g y1 yc (fun _ => x2))
        _ = _ := sum_constantRowLaw_mul hm w (fun y1 => ∑ xc : Fin q, w xc *
              ∑ x2 : Fin q, w x2 * g y1 (fun _ => xc) (fun _ => x2))
    rw [hconst3]
    let c1 : Fin q := edgeGauge P (u a) (u b1) (z (layerAt (u a) (u b1) (u.injective.ne h01)))
    let cc : Fin q := edgeGauge P (u b1) (u c) c1
    let c2 : Fin q := edgeGauge P (u a) (u b2) (z (layerAt (u a) (u b2) (u.injective.ne h02)))
    have hpt : ∀ (x1 xc x2 : Fin q),
        (edgeBadAt P u h01 z (fun _ => x1) ∧ edgeBadAt P u h1c (fun _ => x1) (fun _ => xc) ∧
         edgeBadAt P u h2c (fun _ => x2) (fun _ => xc) ∧ edgeBadAt P u h02 z (fun _ => x2))
          ↔ (x1 = c1 ∧ xc = cc ∧ x2 = c2 ∧ passTest P u t a z) := by
      intro x1 xc x2
      simp only [edgeBadAt, passTest, c1, cc, c2, b1, c, b2]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by rw [h2, h1], h4, ?_⟩
        rw [← h1, ← h2, h3, h4]
      · rintro ⟨rfl, rfl, rfl, hp⟩
        exact ⟨rfl, rfl, hp, rfl⟩
    simp_rw [hpt]
    by_cases hp : passTest P u t a z
    · simp only [hp, and_true]
      have h1 : ∀ x1 xc : Fin q,
          (∑ x2 : Fin q, w x2 * if x1 = c1 ∧ xc = cc ∧ x2 = c2 then (1 : ℝ) else 0)
            = if x1 = c1 ∧ xc = cc then w c2 else 0 := by
        intro x1 xc
        by_cases hx1 : x1 = c1 <;> by_cases hxc : xc = cc <;> simp [hx1, hxc]
      simp_rw [h1]
      have h2 : ∀ x1 : Fin q,
          (∑ xc : Fin q, w xc * if x1 = c1 ∧ xc = cc then w c2 else 0)
            = if x1 = c1 then w cc * w c2 else 0 := by
        intro x1
        by_cases hx1 : x1 = c1 <;> simp [hx1]
      simp_rw [h2]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp [hp]
  · intro f
    have hcond : cycleBad P u t f ↔
        (edgeBadAt P u h01 (f a) (f b1) ∧ edgeBadAt P u h1c (f b1) (f c) ∧
         edgeBadAt P u h2c (f b2) (f c) ∧ edgeBadAt P u h02 (f a) (f b2)) :=
      cycleBad_iff_from_vertex P u t a f
    have hprod : (∏ i ∈ Finset.univ \ ({a} : Finset (Fin 4)), ν (f i))
        = ν (f b1) * ν (f c) * ν (f b2) := by
      have hset : ∀ (i : Fin 4), i ∈ (Finset.univ \ ({a} : Finset (Fin 4))) ↔ i ∈ ({b1, c, b2} : Finset (Fin 4)) := by
        intro i
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.mem_insert]
        rcases hcov i with rfl | rfl | rfl | rfl
        · simp [h01, h0c, h02]
        · simp [h01.symm]
        · simp [h0c.symm]
        · simp [h02.symm]
      have hset' : (Finset.univ \ ({a} : Finset (Fin 4))) = {b1, c, b2} := Finset.ext hset
      rw [hset', Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
      · ring
      · simp [h2c.symm]
      · simp [h1c, h12]
    rw [Finset.prod_singleton, hprod]
    simp only [e4, Equiv.coe_fn_mk, hcond]
    rfl

lemma abs_prod_three_sub_cube_le {a1 a2 a3 h M δ : ℝ}
    (hh0 : 0 ≤ h) (hhM : h ≤ M)
    (h20 : 0 ≤ a2) (h2M : a2 ≤ M) (h30 : 0 ≤ a3) (h3M : a3 ≤ M)
    (d1 : |a1 - h| ≤ δ) (d2 : |a2 - h| ≤ δ) (d3 : |a3 - h| ≤ δ) :
    |a1 * a2 * a3 - h ^ 3| ≤ 3 * M ^ 2 * δ := by
  have hM0 : 0 ≤ M := le_trans hh0 hhM
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) d1
  have hdecomp : a1 * a2 * a3 - h ^ 3
      = (a1 - h) * a2 * a3 + h * (a2 - h) * a3 + h * h * (a3 - h) := by ring
  rw [hdecomp]
  calc
    |(a1 - h) * a2 * a3 + h * (a2 - h) * a3 + h * h * (a3 - h)|
        ≤ |(a1 - h) * a2 * a3| + |h * (a2 - h) * a3| + |h * h * (a3 - h)| := by
          have t1 := abs_add_le ((a1 - h) * a2 * a3 + h * (a2 - h) * a3) (h * h * (a3 - h))
          have t2 := abs_add_le ((a1 - h) * a2 * a3) (h * (a2 - h) * a3)
          linarith
    _ = |a1 - h| * a2 * a3 + h * |a2 - h| * a3 + h * h * |a3 - h| := by
          simp [abs_mul, abs_of_nonneg h20, abs_of_nonneg h30, abs_of_nonneg hh0]
    _ ≤ δ * M * M + M * δ * M + M * M * δ := by
          have t1 : |a1 - h| * a2 * a3 ≤ δ * M * M :=
            mul_le_mul (mul_le_mul d1 h2M h20 hδ0) h3M h30 (mul_nonneg hδ0 hM0)
          have t2 : h * |a2 - h| * a3 ≤ M * δ * M :=
            mul_le_mul (mul_le_mul hhM d2 (abs_nonneg _) hM0) h3M h30 (mul_nonneg hM0 hδ0)
          have t3 : h * h * |a3 - h| ≤ M * M * δ :=
            mul_le_mul (mul_le_mul hhM hhM hh0 hM0) d3 (abs_nonneg _) (mul_nonneg hM0 hM0)
          linarith
    _ = 3 * M ^ 2 * δ := by ring

theorem sum_t_subsetTerm_singleton_le {m q : ℕ} (hm : 0 < m) (hq1 : 1 ≤ q)
    (P : Fin m → Equiv.Perm (Fin q))
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    let w := averageLabelMarginal μ
    let ν := constantRowLaw (m := m) w
    (∑ t : Fin 3, subsetTerm P u t μ ν {a})
      ≤ -((q : ℝ)⁻¹) ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * failCount P u a z)
        + 18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
  intro w ν
  let h : ℝ := (q : ℝ)⁻¹
  let δ : ℝ := Real.sqrt C * ((q : ℝ) ^ 2)⁻¹
  let M : ℝ := (1 + Real.sqrt C) * h
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hhM : h ≤ M := by dsimp [M]; nlinarith [Real.sqrt_nonneg C, hh0]
  have hw_dev : ∀ x : Fin q, |w x - h| ≤ δ :=
    abs_averageLabelMarginal_sub_uniform_le_of_dev hm hC0 hq1 hdev
  have hw0 : ∀ x : Fin q, 0 ≤ w x := fun x => hμ.averageLabelMarginal_nonneg x
  have hw1 : (∑ x : Fin q, w x) = 1 := hμ.averageLabelMarginal_sum hm
  have hwM : ∀ x : Fin q, w x ≤ M := by
    intro x
    have hu := (abs_le.mp (hw_dev x)).2
    have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hqpos (by nlinarith)
    dsimp [M, h, δ] at hu ⊢
    nlinarith [Real.sqrt_nonneg C, hinv]
  have hL1 : (∑ z : Fin m → Fin q, |μ z - ν z|) ≤ 2 * nonconstantRowMass μ :=
    labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hsum_Δ : (∑ z : Fin m → Fin q, (μ z - ν z)) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.2, (isLabelLaw_constantRowLaw (m := m) hw0 hw1).2, sub_self]
  have hsingle : ∀ t : Fin 3,
      subsetTerm P u t μ ν {a}
        ≤ -h ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * if passTest P u t a z then (0 : ℝ) else 1)
          + 6 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * h ^ 4 * nonconstantRowMass μ := by
    intro t
    rw [subsetTerm_singleton_eq hm P u t a μ w]
    have hmain : (∑ z : Fin m → Fin q, (μ z - ν z) *
          (if passTest P u t a z then h ^ 3 else 0))
        = -h ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) *
            if passTest P u t a z then (0 : ℝ) else 1) := by
      have h1 : ∀ z : Fin m → Fin q,
          (μ z - ν z) * (if passTest P u t a z then h ^ 3 else 0)
            = h ^ 3 * (μ z - ν z) - h ^ 3 * ((μ z - ν z) * if passTest P u t a z then (0 : ℝ) else 1) := by
        intro z; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_Δ]
      ring
    rw [← hmain]
    have hdiff : (∑ z : Fin m → Fin q, (μ z - ν z) *
          (if passTest P u t a z then
             w (edgeGauge P (u a) (u (nbr1 t a))
                  (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a))))) *
             w (edgeGauge P (u (nbr1 t a)) (u (opp t a))
                  (edgeGauge P (u a) (u (nbr1 t a))
                    (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a)))))) *
             w (edgeGauge P (u a) (u (nbr2 t a))
                  (z (layerAt (u a) (u (nbr2 t a)) (u.injective.ne (ne_nbr2 t a)))))
           else 0))
        - (∑ z : Fin m → Fin q, (μ z - ν z) * (if passTest P u t a z then h ^ 3 else 0))
        ≤ 3 * M ^ 2 * δ * (2 * nonconstantRowMass μ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        (∑ z : Fin m → Fin q, _)
            ≤ ∑ z : Fin m → Fin q, |μ z - ν z| * (3 * M ^ 2 * δ) := by
              apply Finset.sum_le_sum; intro z _
              rw [← mul_sub]
              refine le_trans (le_abs_self _) ?_
              rw [abs_mul]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              split_ifs
              · exact abs_prod_three_sub_cube_le hh0 hhM (hw0 _) (hwM _) (hw0 _) (hwM _)
                  (hw_dev _) (hw_dev _) (hw_dev _)
              · rw [sub_self, abs_zero]; positivity
        _ = (∑ z : Fin m → Fin q, |μ z - ν z|) * (3 * M ^ 2 * δ) := by rw [← Finset.sum_mul]
        _ ≤ (2 * nonconstantRowMass μ) * (3 * M ^ 2 * δ) :=
              mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = 3 * M ^ 2 * δ * (2 * nonconstantRowMass μ) := by ring
    have heq_err : 3 * M ^ 2 * δ * (2 * nonconstantRowMass μ)
        = 6 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * h ^ 4 * nonconstantRowMass μ := by
      dsimp [M, δ, h]; ring
    linarith
  calc
    (∑ t : Fin 3, subsetTerm P u t μ ν {a})
        ≤ ∑ t : Fin 3,
            (-h ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) *
                if passTest P u t a z then (0 : ℝ) else 1)
              + 6 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * h ^ 4 * nonconstantRowMass μ) :=
          Finset.sum_le_sum (fun t _ => hsingle t)
    _ = -h ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * failCount P u a z)
          + 18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * h ^ 4 * nonconstantRowMass μ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold failCount
          simp_rw [Finset.mul_sum]
          ring

/-! ## Section 4: `StandardTemplateChain` exponent algebra and pointwise bounds -/

lemma StandardTemplateChain.exists_zpow {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hchain : StandardTemplateChain p P) :
    ∃ n : Fin m → ℤ,
      (∀ s : Fin m, P s = p ^ (n s)) ∧
      (∀ s t : Fin m, s.val + 1 = t.val → n t - n s = 1 ∨ n t - n s = -1) := by
  have hind : ∀ k : ℕ, (hk : k < m) →
      ∃ n : Fin (k + 1) → ℤ,
        (∀ s : Fin (k + 1), P ⟨s.val, by omega⟩ = p ^ (n s)) ∧
        (∀ s t : Fin (k + 1), s.val + 1 = t.val → n t - n s = 1 ∨ n t - n s = -1) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro s; have hs0 : s.val = 0 := by omega
          simpa using hchain.1 ⟨s.val, by omega⟩ hs0
        · intro s t hst; omega
    | succ k ih =>
        intro hk
        obtain ⟨n0, hn0, hstep0⟩ := ih (by omega)
        have hstep := hchain.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
        let d : ℤ := if P ⟨k + 1, hk⟩ = p * P ⟨k, by omega⟩ then 1 else -1
        let n : Fin (k + 2) → ℤ := fun s =>
          if h : s.val ≤ k then n0 ⟨s.val, by omega⟩ else n0 ⟨k, by omega⟩ + d
        refine ⟨n, ?_, ?_⟩
        · intro s
          by_cases hs : s.val ≤ k
          · simp only [n, dite_eq_left hs]
            exact hn0 ⟨s.val, by omega⟩
          · have hsk : s.val = k + 1 := by omega
            simp only [n, dite_eq_right hs]
            have hPk : P ⟨k, by omega⟩ = p ^ n0 ⟨k, by omega⟩ := hn0 ⟨k, by omega⟩
            have hseq : (⟨s.val, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext hsk
            rw [hseq]
            by_cases hpos : P ⟨k + 1, hk⟩ = p * P ⟨k, by omega⟩
            · simp only [d, if_pos hpos, hpos, hPk]
              rw [show n0 ⟨k, by omega⟩ + 1 = 1 + n0 ⟨k, by omega⟩ by ring, zpow_add, zpow_one]
            · simp only [d, if_neg hpos]
              have hneg : P ⟨k + 1, hk⟩ = p⁻¹ * P ⟨k, by omega⟩ := hstep.resolve_left hpos
              rw [hneg, hPk, show n0 ⟨k, by omega⟩ + (-1) = -1 + n0 ⟨k, by omega⟩ by ring,
                zpow_add, zpow_neg_one]
        · intro s t hst
          by_cases ht : t.val ≤ k
          · have hs : s.val ≤ k := by omega
            simp only [n, dite_eq_left ht, dite_eq_left hs]
            exact hstep0 ⟨s.val, by omega⟩ ⟨t.val, by omega⟩ hst
          · have hsk : s.val = k := by omega
            simp only [n, dite_eq_right ht, dite_eq_left (by omega : s.val ≤ k)]
            have hseq : (⟨s.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hsk
            rw [hseq]
            dsimp [d]; split_ifs <;> simp
  obtain ⟨n, hn, hstep⟩ := hind (m - 1) (by omega)
  refine ⟨fun s => n ⟨s.val, by omega⟩, ?_, ?_⟩
  · intro s; exact hn ⟨s.val, by omega⟩
  · intro s t hst; exact hstep ⟨s.val, by omega⟩ ⟨t.val, by omega⟩ hst

lemma zpow_apply_mem_exceptional_iff {q : ℕ} {p : Equiv.Perm (Fin q)}
    (hgood : GoodMatchingLaw p p⁻¹) (k : ℤ) (x : Fin q) :
    (p ^ k) x ∈ standardExceptional p ↔ x ∈ standardExceptional p := by
  have h1 : ∀ y : Fin q, p y ∈ standardExceptional p ↔ y ∈ standardExceptional p :=
    exceptionalSet_apply_iff hgood
  have hinv : ∀ y : Fin q, p⁻¹ y ∈ standardExceptional p ↔ y ∈ standardExceptional p :=
    exceptionalSet_symm_apply_iff hgood
  revert x
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ i ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (ih (p x)).trans (h1 x)
  | pred i ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      exact (ih (p⁻¹ x)).trans (hinv x)

lemma zpow_eq_self_of_not_mem_exceptional {q : ℕ} {p : Equiv.Perm (Fin q)}
    {x : Fin q} (hx : x ∉ standardExceptional p) (k : ℤ) (hk : Even k) :
    (p ^ k) x = x := by
  have hp2 : (p ^ (2 : ℕ)) x = x := by
    by_contra hne
    exact hx (Equiv.Perm.mem_supportFinset_iff.mpr hne)
  obtain ⟨j, rfl⟩ := hk
  have hpow : p ^ (j + j) = (p ^ (2 : ℕ)) ^ j := by
    rw [show j + j = (2 : ℤ) * j by ring, zpow_mul]
    norm_cast
  rw [hpow]
  have hp2inv : ((p ^ (2 : ℕ))⁻¹) x = x := by
    calc ((p ^ (2 : ℕ))⁻¹) x = ((p ^ (2 : ℕ))⁻¹) ((p ^ (2 : ℕ)) x) := by rw [hp2]
      _ = x := by simp
  have h1 : ∀ k : ℤ, ((p ^ (2 : ℕ)) ^ k) x = x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hp2, ih]
    | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hp2inv, ih]
  exact h1 j

lemma zpow_two_ne_self_of_mem_exceptional {q : ℕ} {p : Equiv.Perm (Fin q)}
    {x : Fin q} (hx : x ∈ standardExceptional p) :
    (p ^ (2 : ℤ)) x ≠ x ∧ (p ^ (-2 : ℤ)) x ≠ x := by
  have h2 : (p ^ (2 : ℤ)) x ≠ x := by
    have := Equiv.Perm.mem_supportFinset_iff.mp hx
    simpa [zpow_ofNat] using this
  have hm2 : (p ^ (-2 : ℤ)) x ≠ x := by
    intro h
    apply h2
    have h' := congrArg (p ^ (2 : ℤ)) h
    rw [← Equiv.Perm.mul_apply, ← zpow_add] at h'
    norm_num at h'
    exact h'.symm
  exact ⟨h2, hm2⟩

/-- Integer exponent of `passTest P u t a z` when `P s = p ^ (n s)`. -/
def passExp {m : ℕ} (n : Fin m → ℤ) (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (a : Fin 4) : ℤ :=
  let b1 := nbr1 t a
  let c := opp t a
  let b2 := nbr2 t a
  (n (layerAt (u b1) (u c) (u.injective.ne (nbr1_ne_opp t a)))
    - n (layerAt (u c) (u b1) (u.injective.ne (nbr1_ne_opp t a).symm))
    + n (layerAt (u a) (u b1) (u.injective.ne (ne_nbr1 t a)))
    - n (layerAt (u b1) (u a) (u.injective.ne (ne_nbr1 t a).symm)))
  - (n (layerAt (u b2) (u c) (u.injective.ne (nbr2_ne_opp t a)))
    - n (layerAt (u c) (u b2) (u.injective.ne (nbr2_ne_opp t a).symm))
    + n (layerAt (u a) (u b2) (u.injective.ne (ne_nbr2 t a)))
    - n (layerAt (u b2) (u a) (u.injective.ne (ne_nbr2 t a).symm)))

lemma passTest_iff_zpow {m q : ℕ} {p : Equiv.Perm (Fin q)}
    {P : Fin m → Equiv.Perm (Fin q)} {n : Fin m → ℤ}
    (hn : ∀ s : Fin m, P s = p ^ (n s))
    (u : Fin 4 ↪o Fin (m + 1)) (t : Fin 3) (a : Fin 4) (z : Fin m → Fin q) :
    passTest P u t a z ↔
      (p ^ (passExp n u t a))
        (z (layerAt (u a) (u (nbr1 t a)) (u.injective.ne (ne_nbr1 t a))))
        = z (layerAt (u a) (u (nbr2 t a)) (u.injective.ne (ne_nbr2 t a))) := by
  unfold passTest passExp
  have h1c : u (nbr1 t a) ≠ u (opp t a) := u.injective.ne (nbr1_ne_opp t a)
  have h2c : u (nbr2 t a) ≠ u (opp t a) := u.injective.ne (nbr2_ne_opp t a)
  have h01 : u a ≠ u (nbr1 t a) := u.injective.ne (ne_nbr1 t a)
  have h02 : u a ≠ u (nbr2 t a) := u.injective.ne (ne_nbr2 t a)
  rw [edgeGauge_eq_inv_mul_layerAt P h1c, edgeGauge_eq_inv_mul_layerAt P h2c,
      edgeGauge_eq_inv_mul_layerAt P h01, edgeGauge_eq_inv_mul_layerAt P h02]
  rw [hn, hn, hn, hn, hn, hn, hn, hn]
  simp only [Equiv.Perm.mul_apply, ← zpow_neg]
  set e1 : ℤ := -n (layerAt (u (opp t a)) (u (nbr1 t a)) h1c.symm)
    + n (layerAt (u (nbr1 t a)) (u (opp t a)) h1c)
    + (-n (layerAt (u (nbr1 t a)) (u a) h01.symm) + n (layerAt (u a) (u (nbr1 t a)) h01))
  set e2 : ℤ := -n (layerAt (u (opp t a)) (u (nbr2 t a)) h2c.symm)
    + n (layerAt (u (nbr2 t a)) (u (opp t a)) h2c)
    + (-n (layerAt (u (nbr2 t a)) (u a) h02.symm) + n (layerAt (u a) (u (nbr2 t a)) h02))
  have hexp : (n (layerAt (u (nbr1 t a)) (u (opp t a)) h1c)
      - n (layerAt (u (opp t a)) (u (nbr1 t a)) h1c.symm)
      + n (layerAt (u a) (u (nbr1 t a)) h01)
      - n (layerAt (u (nbr1 t a)) (u a) h01.symm))
    - (n (layerAt (u (nbr2 t a)) (u (opp t a)) h2c)
      - n (layerAt (u (opp t a)) (u (nbr2 t a)) h2c.symm)
      + n (layerAt (u a) (u (nbr2 t a)) h02)
      - n (layerAt (u (nbr2 t a)) (u a) h02.symm)) = e1 - e2 := by
    dsimp [e1, e2]; ring
  rw [hexp]
  set x1 := z (layerAt (u a) (u (nbr1 t a)) h01)
  set x2 := z (layerAt (u a) (u (nbr2 t a)) h02)
  have hzmul : ∀ (i j : ℤ) (x : Fin q), (p ^ i) ((p ^ j) x) = (p ^ (i + j)) x := fun i j x => by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
  rw [hzmul, hzmul, hzmul, hzmul]
  constructor
  · intro h
    have h' := congrArg (p ^ (-e2)) h
    simp only [hzmul] at h'
    have hLHS : (p ^ (e1 - e2)) x1 = (p ^ (-e2 + (-n (layerAt (u (opp t a)) (u (nbr1 t a)) h1c.symm)
        + n (layerAt (u (nbr1 t a)) (u (opp t a)) h1c)
        + -n (layerAt (u (nbr1 t a)) (u a) h01.symm)
        + n (layerAt (u a) (u (nbr1 t a)) h01)))) x1 := by
      congr 2; dsimp [e1, e2]; ring
    have hRHS : x2 = (p ^ (-e2 + (-n (layerAt (u (opp t a)) (u (nbr2 t a)) h2c.symm)
        + n (layerAt (u (nbr2 t a)) (u (opp t a)) h2c)
        + (-n (layerAt (u (nbr2 t a)) (u a) h02.symm)
          + n (layerAt (u a) (u (nbr2 t a)) h02))))) x2 := by
      have hz : -e2 + (-n (layerAt (u (opp t a)) (u (nbr2 t a)) h2c.symm)
          + n (layerAt (u (nbr2 t a)) (u (opp t a)) h2c)
          + (-n (layerAt (u (nbr2 t a)) (u a) h02.symm)
            + n (layerAt (u a) (u (nbr2 t a)) h02))) = 0 := by dsimp [e2]; ring
      rw [hz, zpow_zero, Equiv.Perm.coe_one, id_eq]
    rw [hLHS, hRHS]
    exact h'
  · intro h
    have h' := congrArg (p ^ e2) h
    have h1 : (p ^ (e2 + (e1 - e2))) x1
        = (p ^ (-n (layerAt (u (opp t a)) (u (nbr1 t a)) h1c.symm)
            + n (layerAt (u (nbr1 t a)) (u (opp t a)) h1c)
            + -n (layerAt (u (nbr1 t a)) (u a) h01.symm)
            + n (layerAt (u a) (u (nbr1 t a)) h01))) x1 := by
      congr 2; dsimp [e1, e2]; ring
    have h2 : (p ^ e2) x2
        = (p ^ (-n (layerAt (u (opp t a)) (u (nbr2 t a)) h2c.symm)
            + n (layerAt (u (nbr2 t a)) (u (opp t a)) h2c)
            + (-n (layerAt (u (nbr2 t a)) (u a) h02.symm)
              + n (layerAt (u a) (u (nbr2 t a)) h02)))) x2 := by
      congr 2
    simp only [hzmul] at h' ⊢
    exact h1.symm.trans (h'.trans h2)

/-- Uniformly for every `a : Fin 4`:
- `passExp n u 0 a = -(σ1 + σ2)`
- `passExp n u 1 a = -(σ1 - σ2)`
- `passExp n u 2 a = 0`. -/
lemma passExp_values {m : ℕ} {n : Fin m → ℤ}
    (hstep : ∀ s t : Fin m, s.val + 1 = t.val → n t - n s = 1 ∨ n t - n s = -1)
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4) :
    let h01 : (u 0).val < (u 1).val := u.strictMono (by decide : (0 : Fin 4) < 1)
    let h12 : (u 1).val < (u 2).val := u.strictMono (by decide : (1 : Fin 4) < 2)
    let h23 : (u 2).val < (u 3).val := u.strictMono (by decide : (2 : Fin 4) < 3)
    let σ1 : ℤ := n ⟨(u 1).val, by omega⟩ - n ⟨(u 1).val - 1, by omega⟩
    let σ2 : ℤ := n ⟨(u 2).val, by omega⟩ - n ⟨(u 2).val - 1, by omega⟩
    (σ1 = 1 ∨ σ1 = -1) ∧ (σ2 = 1 ∨ σ2 = -1) ∧
    passExp n u 0 a = -(σ1 + σ2) ∧
    passExp n u 1 a = -(σ1 - σ2) ∧
    passExp n u 2 a = 0 := by
  have h01 : (u 0).val < (u 1).val := u.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (u 1).val < (u 2).val := u.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : (u 2).val < (u 3).val := u.strictMono (by decide : (2 : Fin 4) < 3)
  have h02 : (u 0).val < (u 2).val := lt_trans h01 h12
  have h13 : (u 1).val < (u 3).val := lt_trans h12 h23
  have h03 : (u 0).val < (u 3).val := lt_trans h02 h23
  have hs1 := hstep ⟨(u 1).val - 1, by omega⟩ ⟨(u 1).val, by omega⟩ (by dsimp; omega)
  have hs2 := hstep ⟨(u 2).val - 1, by omega⟩ ⟨(u 2).val, by omega⟩ (by dsimp; omega)
  have hlt_eq : ∀ {i j : Fin 4} (h : u i ≠ u j) (_ : (u i).val < (u j).val),
      layerAt (u i) (u j) h = ⟨(u j).val - 1, by have := (u j).isLt; omega⟩ := fun h hlt =>
    layerAt_of_lt h hlt
  have hgt_eq : ∀ {i j : Fin 4} (h : u i ≠ u j) (_ : (u j).val < (u i).val),
      layerAt (u i) (u j) h = ⟨(u j).val, by have := (u i).isLt; omega⟩ := fun h hgt =>
    layerAt_of_gt h hgt
  let fL : Fin 4 → Fin 4 → ℤ := fun i j =>
    if h : i.val < j.val then n ⟨(u j).val - 1, by
      have hlt : (u i).val < (u j).val := u.strictMono h
      have hj := (u j).isLt; omega⟩
    else if h' : j.val < i.val then n ⟨(u j).val, by
      have hgt : (u j).val < (u i).val := u.strictMono h'
      have hi := (u i).isLt; omega⟩
    else 0
  have hfL_eq : ∀ (i j : Fin 4) (h : u i ≠ u j), n (layerAt (u i) (u j) h) = fL i j := by
    intro i j h
    dsimp [fL]
    by_cases hlt : i.val < j.val
    · rw [dif_pos hlt, layerAt_of_lt h (u.strictMono hlt)]
    · have hgt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun heq => h (congrArg u (Fin.ext heq))
        omega
      rw [dif_neg hlt, dif_pos hgt, layerAt_of_gt h (u.strictMono hgt)]
  have hfL_pass : ∀ (t : Fin 3) (x : Fin 4),
      passExp n u t x
        = (fL (nbr1 t x) (opp t x) - fL (opp t x) (nbr1 t x)
            + fL x (nbr1 t x) - fL (nbr1 t x) x)
          - (fL (nbr2 t x) (opp t x) - fL (opp t x) (nbr2 t x)
            + fL x (nbr2 t x) - fL (nbr2 t x) x) := fun t x => by
    unfold passExp
    dsimp only
    rw [hfL_eq, hfL_eq, hfL_eq, hfL_eq, hfL_eq, hfL_eq, hfL_eq, hfL_eq]
  have hf01 : fL 0 1 = n ⟨(u 1).val - 1, by omega⟩ := by dsimp [fL]
  have hf10 : fL 1 0 = n ⟨(u 0).val, by omega⟩ := by dsimp [fL]
  have hf02 : fL 0 2 = n ⟨(u 2).val - 1, by omega⟩ := by dsimp [fL]
  have hf20 : fL 2 0 = n ⟨(u 0).val, by omega⟩ := by dsimp [fL]
  have hf03 : fL 0 3 = n ⟨(u 3).val - 1, by omega⟩ := by dsimp [fL]
  have hf30 : fL 3 0 = n ⟨(u 0).val, by omega⟩ := by dsimp [fL]
  have hf12 : fL 1 2 = n ⟨(u 2).val - 1, by omega⟩ := by dsimp [fL]
  have hf21 : fL 2 1 = n ⟨(u 1).val, by omega⟩ := by dsimp [fL]
  have hf13 : fL 1 3 = n ⟨(u 3).val - 1, by omega⟩ := by dsimp [fL]
  have hf31 : fL 3 1 = n ⟨(u 1).val, by omega⟩ := by dsimp [fL]
  have hf23 : fL 2 3 = n ⟨(u 3).val - 1, by omega⟩ := by dsimp [fL]
  have hf32 : fL 3 2 = n ⟨(u 2).val, by omega⟩ := by dsimp [fL]
  refine ⟨hs1, hs2, ?_, ?_, ?_⟩ <;>
  · match a with
    | 0 | 1 | 2 | 3 =>
      rw [hfL_pass]
      simp only [show nbr1 0 0 = 1 by decide, show opp 0 0 = 2 by decide, show nbr2 0 0 = 3 by decide,
        show nbr1 1 0 = 1 by decide, show opp 1 0 = 3 by decide, show nbr2 1 0 = 2 by decide,
        show nbr1 2 0 = 2 by decide, show opp 2 0 = 1 by decide, show nbr2 2 0 = 3 by decide,
        show nbr1 0 1 = 2 by decide, show opp 0 1 = 3 by decide, show nbr2 0 1 = 0 by decide,
        show nbr1 1 1 = 3 by decide, show opp 1 1 = 2 by decide, show nbr2 1 1 = 0 by decide,
        show nbr1 2 1 = 3 by decide, show opp 2 1 = 0 by decide, show nbr2 2 1 = 2 by decide,
        show nbr1 0 2 = 3 by decide, show opp 0 2 = 0 by decide, show nbr2 0 2 = 1 by decide,
        show nbr1 1 2 = 0 by decide, show opp 1 2 = 1 by decide, show nbr2 1 2 = 3 by decide,
        show nbr1 2 2 = 1 by decide, show opp 2 2 = 3 by decide, show nbr2 2 2 = 0 by decide,
        show nbr1 0 3 = 0 by decide, show opp 0 3 = 1 by decide, show nbr2 0 3 = 2 by decide,
        show nbr1 1 3 = 2 by decide, show opp 1 3 = 0 by decide, show nbr2 1 3 = 1 by decide,
        show nbr1 2 3 = 0 by decide, show opp 2 3 = 2 by decide, show nbr2 2 3 = 1 by decide,
        hf01, hf10, hf02, hf20, hf03, hf30, hf12, hf21, hf13, hf31, hf23, hf32]
      ring

theorem failCount_constantRow_eq_excFrac {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4) (c : Fin q) :
    failCount P u a (fun _ => c) = excFrac (standardExceptional p) u a (fun _ => c) := by
  obtain ⟨n, hn, hstep⟩ := hchain.exists_zpow hm
  obtain ⟨hσ1, hσ2, h0, h1, h2⟩ := passExp_values hstep u a
  unfold failCount excFrac
  simp_rw [passTest_iff_zpow hn u _ a]
  rw [Fin.sum_univ_three, h0, h1, h2]
  have hcard3 : (Finset.univ.erase a).attach.card = 3 := by
    rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hsum_exc : (∑ _b ∈ (Finset.univ.erase a).attach,
        if c ∈ standardExceptional p then (1 : ℝ) else 0) / 3
      = if c ∈ standardExceptional p then (1 : ℝ) else 0 := by
    rw [Finset.sum_const, hcard3, nsmul_eq_mul]; split_ifs <;> norm_num
  rw [hsum_exc]
  have hcheck : ∀ (k : ℤ), (k = 2 ∨ k = -2) →
      ((p ^ k) c = c ↔ c ∉ standardExceptional p) := by
    intro k hk
    constructor
    · intro h
      by_contra hmem
      rcases hk with rfl | rfl
      · exact (zpow_two_ne_self_of_mem_exceptional hmem).1 h
      · exact (zpow_two_ne_self_of_mem_exceptional hmem).2 h
    · intro hnot
      exact zpow_eq_self_of_not_mem_exceptional hnot k (by rcases hk with rfl | rfl <;> decide)
  have hzero : (p ^ (0 : ℤ)) c = c := by simp
  rw [if_pos hzero]
  rcases hσ1 with s1 | s1 <;> rcases hσ2 with s2 | s2 <;>
    rw [s1, s2] <;>
    simp only [show -(1 + 1 : ℤ) = -2 by decide, show -(-1 + -1 : ℤ) = 2 by decide,
      show -(1 + -1 : ℤ) = 0 by decide, show -(-1 + 1 : ℤ) = 0 by decide,
      show -(1 - 1 : ℤ) = 0 by decide, show -(-1 - -1 : ℤ) = 0 by decide,
      show -(1 - -1 : ℤ) = -2 by decide, show -(-1 - 1 : ℤ) = 2 by decide,
      hzero, ite_true, zero_add, add_zero] <;>
    by_cases hc : c ∈ standardExceptional p
  · simp only [hc, (hcheck (-2) (Or.inr rfl)).not.mpr (not_not.mpr hc), ite_true, ite_false, add_zero]
  · simp only [hc, (hcheck (-2) (Or.inr rfl)).mpr hc, ite_true, ite_false, add_zero]
  · simp only [hc, ite_true, zero_add]; exact if_neg (zpow_two_ne_self_of_mem_exceptional hc).2
  · simp only [hc, ite_false, zero_add]; exact if_pos (zpow_eq_self_of_not_mem_exceptional hc (-2) (by decide))
  · simp only [hc, ite_true, add_zero]; exact if_neg (zpow_two_ne_self_of_mem_exceptional hc).1
  · simp only [hc, ite_false, add_zero]; exact if_pos (zpow_eq_self_of_not_mem_exceptional hc 2 (by decide))
  · simp only [hc, ite_true, zero_add]; exact if_neg (zpow_two_ne_self_of_mem_exceptional hc).1
  · simp only [hc, ite_false, zero_add]; exact if_pos (zpow_eq_self_of_not_mem_exceptional hc 2 (by decide))

theorem excFrac_le_failCount {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (u : Fin 4 ↪o Fin (m + 1)) (a : Fin 4) (z : Fin m → Fin q) :
    excFrac (standardExceptional p) u a z ≤ failCount P u a z := by
  obtain ⟨n, hn, hstep⟩ := hchain.exists_zpow hm
  obtain ⟨hσ1, hσ2, he0, he1, he2⟩ := passExp_values hstep u a
  let E := standardExceptional p
  have hE_le1 : excFrac E u a z ≤ 1 := by
    unfold excFrac
    have hcard : (Finset.univ.erase a).attach.card = 3 := by
      rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ b ∈ (Finset.univ.erase a).attach,
          if z (layerAt (u a) (u b.val) (u.injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∈ E
          then (1 : ℝ) else 0) ≤ 3 := by
      calc _ ≤ ∑ _b ∈ (Finset.univ.erase a).attach, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
        _ = 3 := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]; norm_num
    linarith
  have hf_nn : 0 ≤ failCount P u a z :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  by_cases hall_in : ∀ b : {x // x ∈ Finset.univ.erase a},
      z (layerAt (u a) (u b.val) (u.injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∈ E
  · suffices h1 : (1 : ℝ) ≤ failCount P u a z by linarith
    by_contra hlt
    have hall_pass : ∀ t : Fin 3, passTest P u t a z := by
      intro t; by_contra hf
      have hterm : (1 : ℝ) ≤ failCount P u a z := by
        unfold failCount
        have := Finset.single_le_sum
          (f := fun s : Fin 3 => if passTest P u s a z then (0 : ℝ) else 1)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ t)
        simpa [hf] using this
      linarith
    have hp0 := (passTest_iff_zpow hn u 0 a z).mp (hall_pass 0)
    have hp1 := (passTest_iff_zpow hn u 1 a z).mp (hall_pass 1)
    have hp2 := (passTest_iff_zpow hn u 2 a z).mp (hall_pass 2)
    rw [he0] at hp0; rw [he1] at hp1; rw [he2, zpow_zero, Equiv.Perm.coe_one, id_eq] at hp2
    -- Identify the 3 vertices {b1, b2, b3} ≠ a and derive (p ^ (±2)) x = x on E.
    have hcontra_zpow : ∀ (x : Fin q) (k : ℤ), x ∈ E → (k = 2 ∨ k = -2) → (p ^ k) x = x → False := by
      intro x k hx hk heq
      rcases hk with rfl | rfl
      · exact (zpow_two_ne_self_of_mem_exceptional hx).1 heq
      · exact (zpow_two_ne_self_of_mem_exceptional hx).2 heq
    have h2n : ∀ x : ℤ, x = 1 ∨ x = -1 → (-(2 * x) = 2 ∨ -(2 * x) = -2) := by
      rintro x (rfl | rfl) <;> decide
    have h2p : ∀ x : ℤ, x = 1 ∨ x = -1 → (2 * x = 2 ∨ 2 * x = -2) := by
      rintro x (rfl | rfl) <;> decide
    have h01' : (u 0).val < (u 1).val := u.strictMono (by decide : (0 : Fin 4) < 1)
    have h12' : (u 1).val < (u 2).val := u.strictMono (by decide : (1 : Fin 4) < 2)
    have h23' : (u 2).val < (u 3).val := u.strictMono (by decide : (2 : Fin 4) < 3)
    have hu1_lt : (u 1).val < m := by have := (u 3).isLt; omega
    have hu2_lt : (u 2).val < m := by have := (u 3).isLt; omega
    set σ1 : ℤ := n ⟨(u 1).val, hu1_lt⟩ - n ⟨(u 1).val - 1, by omega⟩
    set σ2 : ℤ := n ⟨(u 2).val, hu2_lt⟩ - n ⟨(u 2).val - 1, by omega⟩
    -- Notice: composing hp0, hp1, hp2 cancels one of σ1, σ2 leaving ±2·σ1 or ±2·σ2!
    fin_cases a
    · -- a = 0: hp0: p^(-(σ1+σ2)) z1 = z3, hp1: p^(-(σ1-σ2)) z1 = z2, hp2: z2 = z3
      have hcomb : (p ^ (-(2 * σ2))) (z (layerAt (u 0) (u 1) (u.injective.ne (by decide))))
          = z (layerAt (u 0) (u 1) (u.injective.ne (by decide))) := by
        have h0' : (p ^ (-(σ1 + σ2))) (z (layerAt (u 0) (u 1) _)) = z (layerAt (u 0) (u 3) _) := hp0
        have h1' : (p ^ (-(σ1 - σ2))) (z (layerAt (u 0) (u 1) _)) = z (layerAt (u 0) (u 2) _) := hp1
        have h2' : z (layerAt (u 0) (u 2) _) = z (layerAt (u 0) (u 3) _) := hp2
        have : (p ^ (-(σ1 + σ2))) (z (layerAt (u 0) (u 1) _))
            = (p ^ (-(σ1 - σ2))) (z (layerAt (u 0) (u 1) _)) := h0'.trans (h2'.symm.trans h1'.symm)
        have h' := congrArg (p ^ (σ1 - σ2)) this
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at h'
        have hLHS : (p ^ (-(2 * σ2))) (z (layerAt (u 0) (u 1) (u.injective.ne (by decide))))
            = (p ^ ((σ1 - σ2) + -(σ1 + σ2))) (z (layerAt (u 0) (u 1) (u.injective.ne (by decide)))) := by congr 2; ring
        have hRHS : (p ^ ((σ1 - σ2) + -(σ1 - σ2))) (z (layerAt (u 0) (u 1) (u.injective.ne (by decide))))
            = z (layerAt (u 0) (u 1) (u.injective.ne (by decide))) := by
          rw [show (σ1 - σ2) + -(σ1 - σ2) = 0 by ring, zpow_zero, Equiv.Perm.coe_one, id_eq]
        exact hLHS.trans (h'.trans hRHS)
      exact hcontra_zpow _ _ (hall_in ⟨1, by decide⟩) (h2n σ2 hσ2) hcomb
    · -- a = 1: hp0: p^(-(σ1+σ2)) z2 = z0, hp1: p^(-(σ1-σ2)) z3 = z0, hp2: z3 = z2
      have hcomb : (p ^ (-(2 * σ2))) (z (layerAt (u 1) (u 2) (u.injective.ne (by decide))))
          = z (layerAt (u 1) (u 2) (u.injective.ne (by decide))) := by
        have h0' : (p ^ (-(σ1 + σ2))) (z (layerAt (u 1) (u 2) _)) = z (layerAt (u 1) (u 0) _) := hp0
        have h1' : (p ^ (-(σ1 - σ2))) (z (layerAt (u 1) (u 3) _)) = z (layerAt (u 1) (u 0) _) := hp1
        have h2' : z (layerAt (u 1) (u 3) _) = z (layerAt (u 1) (u 2) _) := hp2
        rw [h2'] at h1'
        have : (p ^ (-(σ1 + σ2))) (z (layerAt (u 1) (u 2) _))
            = (p ^ (-(σ1 - σ2))) (z (layerAt (u 1) (u 2) _)) := h0'.trans h1'.symm
        have h' := congrArg (p ^ (σ1 - σ2)) this
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at h'
        have hLHS : (p ^ (-(2 * σ2))) (z (layerAt (u 1) (u 2) (u.injective.ne (by decide))))
            = (p ^ ((σ1 - σ2) + -(σ1 + σ2))) (z (layerAt (u 1) (u 2) (u.injective.ne (by decide)))) := by congr 2; ring
        have hRHS : (p ^ ((σ1 - σ2) + -(σ1 - σ2))) (z (layerAt (u 1) (u 2) (u.injective.ne (by decide))))
            = z (layerAt (u 1) (u 2) (u.injective.ne (by decide))) := by
          rw [show (σ1 - σ2) + -(σ1 - σ2) = 0 by ring, zpow_zero, Equiv.Perm.coe_one, id_eq]
        exact hLHS.trans (h'.trans hRHS)
      exact hcontra_zpow _ _ (hall_in ⟨2, by decide⟩) (h2n σ2 hσ2) hcomb
    · -- a = 2: hp0: p^(-(σ1+σ2)) z3 = z1, hp1: p^(-(σ1-σ2)) z0 = z3, hp2: z1 = z0
      have hcomb : (p ^ (-(2 * σ1))) (z (layerAt (u 2) (u 0) (u.injective.ne (by decide))))
          = z (layerAt (u 2) (u 0) (u.injective.ne (by decide))) := by
        have h0' : (p ^ (-(σ1 + σ2))) (z (layerAt (u 2) (u 3) _)) = z (layerAt (u 2) (u 1) _) := hp0
        have h1' : (p ^ (-(σ1 - σ2))) (z (layerAt (u 2) (u 0) _)) = z (layerAt (u 2) (u 3) _) := hp1
        have h2' : z (layerAt (u 2) (u 1) _) = z (layerAt (u 2) (u 0) _) := hp2
        rw [← h1', h2'] at h0'
        rw [← Equiv.Perm.mul_apply, ← zpow_add] at h0'
        convert h0' using 1
        congr 2; ring
      exact hcontra_zpow _ _ (hall_in ⟨0, by decide⟩) (h2n σ1 hσ1) hcomb
    · -- a = 3: hp0: p^(-(σ1+σ2)) z0 = z2, hp1: p^(-(σ1-σ2)) z2 = z1, hp2: z0 = z1
      have hcomb : (p ^ (-(2 * σ1))) (z (layerAt (u 3) (u 0) (u.injective.ne (by decide))))
          = z (layerAt (u 3) (u 0) (u.injective.ne (by decide))) := by
        have h0' : (p ^ (-(σ1 + σ2))) (z (layerAt (u 3) (u 0) _)) = z (layerAt (u 3) (u 2) _) := hp0
        have h1' : (p ^ (-(σ1 - σ2))) (z (layerAt (u 3) (u 2) _)) = z (layerAt (u 3) (u 1) _) := hp1
        have h2' : z (layerAt (u 3) (u 0) _) = z (layerAt (u 3) (u 1) _) := hp2
        rw [← h0', ← h2'] at h1'
        rw [← Equiv.Perm.mul_apply, ← zpow_add] at h1'
        convert h1' using 1
        congr 2; ring
      exact hcontra_zpow _ _ (hall_in ⟨0, by decide⟩) (h2n σ1 hσ1) hcomb
  · by_cases hall_out : ∀ b : {x // x ∈ Finset.univ.erase a},
        z (layerAt (u a) (u b.val) (u.injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∉ E
    · have hz : excFrac E u a z = 0 := by
        unfold excFrac
        have : (∑ b ∈ (Finset.univ.erase a).attach,
              if z (layerAt (u a) (u b.val) (u.injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∈ E
              then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun b _ => if_neg (hall_out b))
        rw [this, zero_div]
      rw [hz]; exact hf_nn
    · push Not at hall_in hall_out
      obtain ⟨b_out, hb_out⟩ := hall_in
      obtain ⟨b_in, hb_in⟩ := hall_out
      have hne_v : b_in.val ≠ b_out.val := fun h => by
        have := Subtype.ext h; subst this; exact hb_out hb_in
      have hpair_pos : ∃ t' : Fin 3,
          (nbr1 t' a = b_in.val ∧ nbr2 t' a = b_out.val) ∨
          (nbr1 t' a = b_out.val ∧ nbr2 t' a = b_in.val) := by
        have h1' : b_in.val ≠ a := (Finset.mem_erase.mp b_in.prop).1
        have h2' : b_out.val ≠ a := (Finset.mem_erase.mp b_out.prop).1
        clear * - h1' h2' hne_v
        fin_cases a <;> fin_cases b_in <;> fin_cases b_out <;>
          simp_all <;>
          first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      obtain ⟨t1, ht1⟩ := hpair_pos
      have hfail : ¬ passTest P u t1 a z := by
        intro hp
        rw [passTest_iff_zpow hn u t1 a z] at hp
        have hmem := (zpow_apply_mem_exceptional_iff hgood (passExp n u t1 a)
          (z (layerAt (u a) (u (nbr1 t1 a)) (u.injective.ne (ne_nbr1 t1 a))))).symm
        change (p ^ passExp n u t1 a) (z (layerAt (u a) (u (nbr1 t1 a)) (u.injective.ne (ne_nbr1 t1 a))))
          = z (layerAt (u a) (u (nbr2 t1 a)) (u.injective.ne (ne_nbr2 t1 a))) at hp
        rw [hp] at hmem
        rcases ht1 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · have m1 : z (layerAt (u a) (u (nbr1 t1 a)) (u.injective.ne (ne_nbr1 t1 a))) ∈ E := by simpa [r1] using hb_in
          have m2 : z (layerAt (u a) (u (nbr2 t1 a)) (u.injective.ne (ne_nbr2 t1 a))) ∉ E := by simpa [r2] using hb_out
          exact m2 (hmem.mp m1)
        · have m1 : z (layerAt (u a) (u (nbr1 t1 a)) (u.injective.ne (ne_nbr1 t1 a))) ∉ E := by simpa [r1] using hb_out
          have m2 : z (layerAt (u a) (u (nbr2 t1 a)) (u.injective.ne (ne_nbr2 t1 a))) ∈ E := by simpa [r2] using hb_in
          exact m1 (hmem.mpr m2)
      have h1_le : (1 : ℝ) ≤ failCount P u a z := by
        unfold failCount
        have := Finset.single_le_sum
          (f := fun s : Fin 3 => if passTest P u s a z then (0 : ℝ) else 1)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ t1)
        simpa [hfail] using this
      linarith

/-! ## Section 5: Consecutive windows and `universalFourCost_holds` -/

lemma goodMatchingLaw_of_steps {q : ℕ} {p p' R' : Equiv.Perm (Fin q)}
    (hgood : GoodMatchingLaw p p⁻¹)
    (hp' : p' = p ∨ p' = p⁻¹) (hR' : R' = p ∨ R' = p⁻¹) :
    GoodMatchingLaw p' R' ∧ exceptionalSet p' = standardExceptional p ∧ p' * R' = R' * p' := by
  have hcyc : p'.cycleType = p.cycleType := by
    rcases hp' with rfl | rfl
    · rfl
    · exact Equiv.Perm.cycleType_inv p
  have hR_case : R' = p' ∨ R' = p'⁻¹ := by
    rcases hp' with rfl | rfl <;> rcases hR' with rfl | rfl <;> simp
  have hgood' : GoodMatchingLaw p' R' := by
    rcases hgood with ⟨k, hc, hq, _⟩
    exact ⟨k, hcyc.trans hc, hq, hR_case⟩
  have hEeq : exceptionalSet p' = standardExceptional p := by
    unfold exceptionalSet standardExceptional
    rcases hp' with rfl | rfl
    · rfl
    · ext x
      simp only [Equiv.Perm.mem_supportFinset_iff, sq, ← mul_inv_rev]
      constructor
      · intro h hx
        apply h
        calc (p * p)⁻¹ x = (p * p)⁻¹ ((p * p) x) := by rw [hx]
          _ = x := by simp
      · intro h hx
        apply h
        calc (p * p) x = (p * p) ((p * p)⁻¹ x) := by rw [hx]
          _ = x := by simp
  have hcomm : p' * R' = R' * p' := by
    rcases hR_case with rfl | rfl <;> simp
  exact ⟨hgood', hEeq, hcomm⟩

/-- The consecutive 4-element embedding `{k, k+1, k+2, k+3}` inside `Fin (m + 1)`. -/
def consecEmb {m : ℕ} (k : ℕ) (hk : k + 3 ≤ m) : Fin 4 ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (fun i : Fin 4 => ⟨k + i.val, by omega⟩)
    (fun i j hij => by dsimp; exact Nat.add_lt_add_left hij k)

@[simp] lemma consecEmb_val {m : ℕ} (k : ℕ) (hk : k + 3 ≤ m) (i : Fin 4) :
    (consecEmb k hk i).val = k + i.val := rfl

theorem sum_failCount_consecutive_eq_sum_insertionFail {m q : ℕ}
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (k : ℕ) (hk : k + 3 ≤ m) (z : Fin m → Fin q) :
    let P0 := P ⟨k, by omega⟩
    let P1 := P ⟨k + 1, by omega⟩
    let P2 := P ⟨k + 2, by omega⟩
    let p' := P1 * P0⁻¹
    let R' := P2 * P1⁻¹
    let triple : Fin q × Fin q × Fin q :=
      (P0 (z ⟨k, by omega⟩), P1 (z ⟨k + 1, by omega⟩), P2 (z ⟨k + 2, by omega⟩))
    (∑ a : Fin 4, failCount P (consecEmb k hk) a z)
      = ∑ v : Fin 4, insertionFail (fourTuple (paperMatchingArray p' R')
          (paperMatchingArray p' R') (paperMatchingArray p' R') (paperMatchingArray p' R')) v triple := by
  intro P0 P1 P2 p' R' triple
  have hp'_step : p' = p ∨ p' = p⁻¹ := by
    rcases hchain.2 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl with h | h
    · left; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
    · right; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
  have hR'_step : R' = p ∨ R' = p⁻¹ := by
    rcases hchain.2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ rfl with h | h
    · left; dsimp [R', P2, P1]; rw [h]; simp [mul_assoc]
    · right; dsimp [R', P2, P1]; rw [h]; simp [mul_assoc]
  obtain ⟨hgood', _, _⟩ := goodMatchingLaw_of_steps hgood hp'_step hR'_step
  let x := triple.1; let y := triple.2.1; let w := triple.2.2
  have hLHS : (∑ a : Fin 4, failCount P (consecEmb k hk) a z)
      = 12 - ∑ a : Fin 4, ∑ t : Fin 3, if passTest P (consecEmb k hk) t a z then (1 : ℝ) else 0 := by
    unfold failCount
    have h1 : ∀ a : Fin 4,
        (∑ t : Fin 3, if passTest P (consecEmb k hk) t a z then (0 : ℝ) else 1)
          = 3 - ∑ t : Fin 3, if passTest P (consecEmb k hk) t a z then (1 : ℝ) else 0 := by
      intro a
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [hLHS, sum_insertionFail_eq_twelve_sub_quad]
  congr 1
  simp only [Fin.sum_univ_four, Fin.sum_univ_three,
    quadOriented_update_zero_0123, quadOriented_update_zero_0132 p' R' hgood',
    quadOriented_update_zero_0213 p' R' hgood',
    quadOriented_update_one_0123, quadOriented_update_one_0132, quadOriented_update_one_0213,
    quadOriented_update_two_0123, quadOriented_update_two_0132, quadOriented_update_two_0213,
    quadOriented_update_three_0123, quadOriented_update_three_0132,
    quadOriented_update_three_0213]
  obtain ⟨n, hn, hstep⟩ := hchain.exists_zpow (by omega : 0 < m)
  let s1 : ℤ := n ⟨k + 1, by omega⟩ - n ⟨k, by omega⟩
  let s2 : ℤ := n ⟨k + 2, by omega⟩ - n ⟨k + 1, by omega⟩
  have hP0_eq : P0 = p ^ n ⟨k, by omega⟩ := hn ⟨k, by omega⟩
  have hP1_eq : P1 = p ^ n ⟨k + 1, by omega⟩ := hn ⟨k + 1, by omega⟩
  have hP2_eq : P2 = p ^ n ⟨k + 2, by omega⟩ := hn ⟨k + 2, by omega⟩
  have hp'_eq : p' = p ^ s1 := by
    dsimp [p', s1]; rw [hP1_eq, hP0_eq, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  have hR'_eq : R' = p ^ s2 := by
    dsimp [R', s2]; rw [hP2_eq, hP1_eq, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  have hσ1 : n ⟨(consecEmb k hk 1).val, by simp; omega⟩ - n ⟨(consecEmb k hk 1).val - 1, by simp; omega⟩ = s1 := by
    dsimp [s1]
  have hσ2 : n ⟨(consecEmb k hk 2).val, by simp; omega⟩ - n ⟨(consecEmb k hk 2).val - 1, by simp; omega⟩ = s2 := by
    dsimp [s2]
  have he : ∀ (a : Fin 4),
      passExp n (consecEmb k hk) 0 a = -(s1 + s2) ∧
      passExp n (consecEmb k hk) 1 a = -(s1 - s2) ∧
      passExp n (consecEmb k hk) 2 a = 0 := fun a => by
    have hh := (passExp_values hstep (consecEmb k hk) a).2.2
    rw [hσ1, hσ2] at hh
    exact hh
  have hconv : ∀ (a : Fin 4) (t : Fin 3) (e_rhs : ℤ) (i j : Fin 3),
      n ⟨k + j.val, by omega⟩ + passExp n (consecEmb k hk) t a - n ⟨k + i.val, by omega⟩ = e_rhs →
      (layerAt (consecEmb k hk a) (consecEmb k hk (nbr1 t a))
        ((consecEmb k hk).injective.ne (ne_nbr1 t a)) = ⟨k + i.val, by omega⟩) →
      (layerAt (consecEmb k hk a) (consecEmb k hk (nbr2 t a))
        ((consecEmb k hk).injective.ne (ne_nbr2 t a)) = ⟨k + j.val, by omega⟩) →
      (passTest P (consecEmb k hk) t a z ↔
        (p ^ e_rhs) (P ⟨k + i.val, by omega⟩ (z ⟨k + i.val, by omega⟩))
          = P ⟨k + j.val, by omega⟩ (z ⟨k + j.val, by omega⟩)) := by
    intro a t e_rhs i j hexp hi hj
    rw [passTest_iff_zpow hn (consecEmb k hk) t a z]
    have hl : z (layerAt (consecEmb k hk a) (consecEmb k hk (nbr1 t a))
        ((consecEmb k hk).injective.ne (ne_nbr1 t a))) = z ⟨k + i.val, by omega⟩ := by
      congr 1
    have hr : z (layerAt (consecEmb k hk a) (consecEmb k hk (nbr2 t a))
        ((consecEmb k hk).injective.ne (ne_nbr2 t a))) = z ⟨k + j.val, by omega⟩ := by
      congr 1
    rw [hl, hr, hn ⟨k + i.val, by omega⟩, hn ⟨k + j.val, by omega⟩]
    set ni : ℤ := n ⟨k + i.val, by omega⟩
    set nj : ℤ := n ⟨k + j.val, by omega⟩
    constructor
    · intro h
      have h' := congrArg (p ^ nj) h
      rw [← Equiv.Perm.mul_apply, ← zpow_add] at h'
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      have hidx : nj + passExp n (consecEmb k hk) t a = e_rhs + ni := by linarith
      rwa [hidx] at h'
    · intro h
      have h' := congrArg (p ^ (-nj)) h
      rw [← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add] at h'
      have hidx : -nj + e_rhs + ni = passExp n (consecEmb k hk) t a := by linarith
      have hidx2 : -nj + nj = 0 := by ring
      simpa [← add_assoc, hidx, hidx2] using h'
  have hlay_lt : ∀ (a b : Fin 4) (hab : a ≠ b) (hlt : a.val < b.val),
      layerAt (consecEmb k hk a) (consecEmb k hk b) ((consecEmb k hk).injective.ne hab)
        = ⟨k + b.val - 1, by have := b.isLt; omega⟩ := fun a b hab hlt => by
    apply Fin.ext; rw [layerAt_of_lt _ (by simp only [consecEmb_val]; omega)]; rfl
  have hlay_gt : ∀ (a b : Fin 4) (hab : a ≠ b) (hgt : b.val < a.val),
      layerAt (consecEmb k hk a) (consecEmb k hk b) ((consecEmb k hk).injective.ne hab)
        = ⟨k + b.val, by have := a.isLt; omega⟩ := fun a b hab hgt => by
    apply Fin.ext; rw [layerAt_of_gt _ (by simp only [consecEmb_val]; omega)]; rfl
  have hP0_z : P ⟨k + (0 : Fin 3).val, by omega⟩ (z ⟨k + (0 : Fin 3).val, by omega⟩) = x := rfl
  have hP1_z : P ⟨k + (1 : Fin 3).val, by omega⟩ (z ⟨k + (1 : Fin 3).val, by omega⟩) = y := rfl
  have hP2_z : P ⟨k + (2 : Fin 3).val, by omega⟩ (z ⟨k + (2 : Fin 3).val, by omega⟩) = w := rfl
  have h00 : passTest P (consecEmb k hk) 0 0 z ↔ w = x := by
    have h := hconv 0 0 0 0 2 (by rw [(he 0).1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 0 0 = 1 by decide]; rw [hlay_lt 0 1 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 0 0 = 3 by decide]; rw [hlay_lt 0 3 (by decide) (by decide)]; apply Fin.ext; simp)
    simpa [hP0_z, hP2_z, eq_comm] using h
  have h01 : passTest P (consecEmb k hk) 1 0 z ↔ y = R' x := by
    have h := hconv 0 1 s2 0 1 (by rw [(he 0).2.1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 1 0 = 1 by decide]; rw [hlay_lt 0 1 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 1 0 = 2 by decide]; rw [hlay_lt 0 2 (by decide) (by decide)]; apply Fin.ext; simp)
    rw [hP0_z, hP1_z, ← hR'_eq, eq_comm] at h; exact h
  have h02 : passTest P (consecEmb k hk) 2 0 z ↔ w = R' y := by
    have h := hconv 0 2 s2 1 2 (by rw [(he 0).2.2]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 2 0 = 2 by decide]; rw [hlay_lt 0 2 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 2 0 = 3 by decide]; rw [hlay_lt 0 3 (by decide) (by decide)]; apply Fin.ext; simp)
    rw [hP1_z, hP2_z, ← hR'_eq, eq_comm] at h; exact h
  have h10 : passTest P (consecEmb k hk) 0 1 z ↔ (R' * p').symm ((R' * p').symm (R' y)) = x := by
    have h := hconv 1 0 (-2 * s1 - s2) 1 0 (by rw [(he 1).1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 0 1 = 2 by decide]; rw [hlay_lt 1 2 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 0 1 = 0 by decide]; rw [hlay_gt 1 0 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : (R' * p').symm ((R' * p').symm (R' y)) = (p ^ (-2 * s1 - s2)) y := by
      rw [show (R' * p').symm = (R' * p')⁻¹ from rfl, hR'_eq, hp'_eq,
        ← zpow_add, ← zpow_neg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP1_z, hP0_z, hrhs] using h
  have h11 : passTest P (consecEmb k hk) 1 1 z ↔ p'.symm ((R' * p').symm (R' w)) = x := by
    have h := hconv 1 1 (-2 * s1) 2 0 (by rw [(he 1).2.1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 1 1 = 3 by decide]; rw [hlay_lt 1 3 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 1 1 = 0 by decide]; rw [hlay_gt 1 0 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : p'.symm ((R' * p').symm (R' w)) = (p ^ (-2 * s1)) w := by
      rw [show p'.symm = p'⁻¹ from rfl, show (R' * p').symm = (R' * p')⁻¹ from rfl,
        hR'_eq, hp'_eq, ← zpow_add, ← zpow_neg, ← zpow_neg,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP2_z, hP0_z, hrhs] using h
  have h12 : passTest P (consecEmb k hk) 2 1 z ↔ p' ((p' * (R' * p').symm) (p'.symm w)) = y := by
    have h := hconv 1 2 (-s2) 2 1 (by rw [(he 1).2.2]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 2 1 = 3 by decide]; rw [hlay_lt 1 3 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 2 1 = 2 by decide]; rw [hlay_lt 1 2 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : p' ((p' * (R' * p').symm) (p'.symm w)) = (p ^ (-s2)) w := by
      rw [show p'.symm = p'⁻¹ from rfl, show (R' * p').symm = (R' * p')⁻¹ from rfl,
        hR'_eq, hp'_eq, ← zpow_add, ← zpow_neg, ← zpow_neg, ← zpow_add,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    rw [hP2_z, hP1_z, ← hrhs] at h; exact h
  have h20 : passTest P (consecEmb k hk) 0 2 z ↔ p' ((R' * p').symm ((R' * p').symm w)) = y := by
    have h := hconv 2 0 (-s1 - 2 * s2) 2 1 (by rw [(he 2).1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 0 2 = 3 by decide]; rw [hlay_lt 2 3 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 0 2 = 1 by decide]; rw [hlay_gt 2 1 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : p' ((R' * p').symm ((R' * p').symm w)) = (p ^ (-s1 - 2 * s2)) w := by
      rw [show (R' * p').symm = (R' * p')⁻¹ from rfl, hR'_eq, hp'_eq,
        ← zpow_add, ← zpow_neg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP2_z, hP1_z, hrhs] using h
  have h21 : passTest P (consecEmb k hk) 1 2 z ↔ R' ((R' * p') (p'.symm x)) = w := by
    have h := hconv 2 1 (2 * s2) 0 2 (by rw [(he 2).2.1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 1 2 = 0 by decide]; rw [hlay_gt 2 0 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 1 2 = 3 by decide]; rw [hlay_lt 2 3 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : R' ((R' * p') (p'.symm x)) = (p ^ (2 * s2)) x := by
      rw [show p'.symm = p'⁻¹ from rfl, hR'_eq, hp'_eq, ← zpow_add, ← zpow_neg,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    rw [hP0_z, hP2_z, ← hrhs] at h; exact h
  have h22 : passTest P (consecEmb k hk) 2 2 z ↔ (p' * (R' * p').symm) (p'.symm (R' y)) = x := by
    have h := hconv 2 2 (-s1) 1 0 (by rw [(he 2).2.2]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 2 2 = 1 by decide]; rw [hlay_gt 2 1 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 2 2 = 0 by decide]; rw [hlay_gt 2 0 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : (p' * (R' * p').symm) (p'.symm (R' y)) = (p ^ (-s1)) y := by
      rw [show p'.symm = p'⁻¹ from rfl, show (R' * p').symm = (R' * p')⁻¹ from rfl,
        hR'_eq, hp'_eq, ← zpow_add, ← zpow_neg, ← zpow_neg, ← zpow_add,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP1_z, hP0_z, hrhs] using h
  have h30 : passTest P (consecEmb k hk) 0 3 z ↔ R' (p' ((R' * p').symm x)) = w := by
    have h := hconv 3 0 0 0 2 (by rw [(he 3).1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 0 3 = 0 by decide]; rw [hlay_gt 3 0 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 0 3 = 2 by decide]; rw [hlay_gt 3 2 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : R' (p' ((R' * p').symm x)) = (p ^ (0 : ℤ)) x := by
      rw [show (R' * p').symm = (R' * p')⁻¹ from rfl, hR'_eq, hp'_eq,
        ← zpow_add, ← zpow_neg, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP0_z, hP2_z, hrhs] using h
  have h31 : passTest P (consecEmb k hk) 1 3 z ↔ (R' * p') (p'.symm ((R' * p').symm w)) = y := by
    have h := hconv 3 1 (-s1) 2 1 (by rw [(he 3).2.1]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 1 3 = 2 by decide]; rw [hlay_gt 3 2 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 1 3 = 1 by decide]; rw [hlay_gt 3 1 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : (R' * p') (p'.symm ((R' * p').symm w)) = (p ^ (-s1)) w := by
      rw [show p'.symm = p'⁻¹ from rfl, show (R' * p').symm = (R' * p')⁻¹ from rfl,
        hR'_eq, hp'_eq, ← zpow_add, ← zpow_neg, ← zpow_neg,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    simpa [hP2_z, hP1_z, hrhs] using h
  have h32 : passTest P (consecEmb k hk) 2 3 z ↔ R' (p' ((p' * (R' * p').symm) x)) = y := by
    have h := hconv 3 2 s1 0 1 (by rw [(he 3).2.2]; dsimp [s1, s2]; ring)
      (by simp only [show nbr1 2 3 = 0 by decide]; rw [hlay_gt 3 0 (by decide) (by decide)]; apply Fin.ext; simp)
      (by simp only [show nbr2 2 3 = 1 by decide]; rw [hlay_gt 3 1 (by decide) (by decide)]; apply Fin.ext; simp)
    have hrhs : R' (p' ((p' * (R' * p').symm) x)) = (p ^ s1) x := by
      rw [show (R' * p').symm = (R' * p')⁻¹ from rfl, hR'_eq, hp'_eq,
        ← zpow_add, ← zpow_neg, ← zpow_add,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
      congr 2; ring
    rw [hP0_z, hP1_z, ← hrhs] at h; exact h
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, x, y, w]

lemma excFrac_consecutive_eq {m q : ℕ}
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (k : ℕ) (hk : k + 3 ≤ m) (a : Fin 4) (z : Fin m → Fin q) :
    let P0 := P ⟨k, by omega⟩
    let P1 := P ⟨k + 1, by omega⟩
    let P2 := P ⟨k + 2, by omega⟩
    let p' := P1 * P0⁻¹
    let triple : Fin q × Fin q × Fin q :=
      (P0 (z ⟨k, by omega⟩), P1 (z ⟨k + 1, by omega⟩), P2 (z ⟨k + 2, by omega⟩))
    excFrac (standardExceptional p) (consecEmb k hk) a z = exceptionalFraction p' triple := by
  intro P0 P1 P2 p' triple
  have hp'_step : p' = p ∨ p' = p⁻¹ := by
    rcases hchain.2 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl with h | h
    · left; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
    · right; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
  have hEeq := (goodMatchingLaw_of_steps hgood hp'_step (Or.inl rfl)).2.1
  obtain ⟨n, hn, _⟩ := hchain.exists_zpow (by omega : 0 < m)
  have hmem : ∀ (s : Fin m) (x : Fin q), P s x ∈ standardExceptional p ↔ x ∈ standardExceptional p := by
    intro s x; rw [hn s]; exact zpow_apply_mem_exceptional_iff hgood (n s) x
  unfold excFrac exceptionalFraction
  simp only [hEeq, hmem ⟨k, by omega⟩, hmem ⟨k + 1, by omega⟩, hmem ⟨k + 2, by omega⟩]
  congr 1
  let ind : Fin m → ℝ := fun s => if z s ∈ standardExceptional p then 1 else 0
  have hrew : (∑ b ∈ (Finset.univ.erase a).attach,
        ind (layerAt (consecEmb k hk a) (consecEmb k hk b.val)
          ((consecEmb k hk).injective.ne (Finset.mem_erase.mp b.prop).1.symm)))
      = ∑ s ∈ ({⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} : Finset (Fin m)), ind s := by
    refine Finset.sum_bij
      (fun (b : {x // x ∈ Finset.univ.erase a}) _ =>
        layerAt (consecEmb k hk a) (consecEmb k hk b.val)
          ((consecEmb k hk).injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ?_ ?_ ?_ ?_
    · intro b _
      have hne : b.val ≠ a := (Finset.mem_erase.mp b.prop).1
      have ha4 : a.val < 4 := a.isLt
      have hb4 : b.val.val < 4 := b.val.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : a.val < b.val.val
      · rw [layerAt_of_lt _ (by simp; omega)]
        have : b.val.val = 1 ∨ b.val.val = 2 ∨ b.val.val = 3 := by omega
        rcases this with h | h | h
        · left; exact Fin.ext (by simp; omega)
        · right; left; exact Fin.ext (by simp; omega)
        · right; right; exact Fin.ext (by simp; omega)
      · have hgt : b.val.val < a.val := by
          have : b.val.val ≠ a.val := fun h => hne (Fin.ext h); omega
        rw [layerAt_of_gt _ (by simp; omega)]
        have : b.val.val = 0 ∨ b.val.val = 1 ∨ b.val.val = 2 := by omega
        rcases this with h | h | h
        · left; exact Fin.ext (by simp; omega)
        · right; left; exact Fin.ext (by simp; omega)
        · right; right; exact Fin.ext (by simp; omega)
    · intro b1 _ b2 _ heq
      apply Subtype.ext
      apply (consecEmb k hk).injective
      exact layerAt_injective (consecEmb k hk a) _ _ _ _ heq
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hsval : s.val = k ∨ s.val = k + 1 ∨ s.val = k + 2 := by
        rcases hs with rfl | rfl | rfl <;> simp
      have ha4 : a.val < 4 := a.isLt
      let b : Fin 4 := if hlt : s.val < k + a.val then ⟨s.val - k, by rcases hsval with h | h | h <;> omega⟩
                       else ⟨s.val - k + 1, by rcases hsval with h | h | h <;> omega⟩
      have hbne : b ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp [b] at this
        split_ifs at this <;> dsimp at this <;> omega
      refine ⟨⟨b, Finset.mem_erase.mpr ⟨hbne, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, ?_⟩
      apply Fin.ext
      by_cases hlt : s.val < k + a.val
      · have hbv : b.val = s.val - k := by simp [b, hlt]
        rw [layerAt_of_gt _ (by simp [hbv]; omega)]; simp [hbv]; omega
      · have hbv : b.val = s.val - k + 1 := by simp [b, hlt]
        rw [layerAt_of_lt _ (by simp [hbv]; omega)]; simp [hbv]; omega
    · intro _ _; rfl
  rw [show (∑ b ∈ (Finset.univ.erase a).attach,
        if z (layerAt (consecEmb k hk a) (consecEmb k hk b.val)
          ((consecEmb k hk).injective.ne (Finset.mem_erase.mp b.prop).1.symm)) ∈ standardExceptional p
        then (1 : ℝ) else 0) = _ from hrew]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · dsimp only [ind, triple, P0, P1, P2]
    have hm0 := hmem ⟨k, by omega⟩ (z ⟨k, by omega⟩)
    have hm1 := hmem ⟨k + 1, by omega⟩ (z ⟨k + 1, by omega⟩)
    have hm2 := hmem ⟨k + 2, by omega⟩ (z ⟨k + 2, by omega⟩)
    simp only [hm0, hm1, hm2]
    ring
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

theorem sum_failCount_sub_excFrac_consecutive_ge {m q : ℕ}
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (k : ℕ) (hk : k + 3 ≤ m) (z : Fin m → Fin q) :
    (∑ a : Fin 4, (failCount P (consecEmb k hk) a z
        - excFrac (standardExceptional p) (consecEmb k hk) a z))
      ≥ if z ⟨k, by omega⟩ = z ⟨k + 1, by omega⟩ ∧ z ⟨k + 1, by omega⟩ = z ⟨k + 2, by omega⟩
        then (0 : ℝ) else 1 := by
  let P0 := P ⟨k, by omega⟩
  let P1 := P ⟨k + 1, by omega⟩
  let P2 := P ⟨k + 2, by omega⟩
  let p' := P1 * P0⁻¹
  let R' := P2 * P1⁻¹
  let triple : Fin q × Fin q × Fin q :=
    (P0 (z ⟨k, by omega⟩), P1 (z ⟨k + 1, by omega⟩), P2 (z ⟨k + 2, by omega⟩))
  have hp'_step : p' = p ∨ p' = p⁻¹ := by
    rcases hchain.2 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl with h | h
    · left; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
    · right; dsimp [p', P1, P0]; rw [h]; simp [mul_assoc]
  have hR'_step : R' = p ∨ R' = p⁻¹ := by
    rcases hchain.2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ rfl with h | h
    · left; dsimp [R', P2, P1]; rw [h]; simp [mul_assoc]
    · right; dsimp [R', P2, P1]; rw [h]; simp [mul_assoc]
  have hgood' : GoodMatchingLaw p' R' := (goodMatchingLaw_of_steps hgood hp'_step hR'_step).1
  have hfc := universalFourCost_holds hgood' triple
  rw [Finset.sum_sub_distrib, sum_failCount_consecutive_eq_sum_insertionFail hgood hchain k hk z]
  have hexc : (∑ a : Fin 4, excFrac (standardExceptional p) (consecEmb k hk) a z)
      = 4 * exceptionalFraction p' triple := by
    have hsum : (∑ a : Fin 4, excFrac (standardExceptional p) (consecEmb k hk) a z)
        = ∑ _a : Fin 4, exceptionalFraction p' triple :=
      Finset.sum_congr rfl (fun a _ => excFrac_consecutive_eq hgood hchain k hk a z)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [hexc]
  have hmatch : paperMatchingArray p' R' triple.1 triple.2.1 triple.2.2 = 0
      ↔ ¬ (z ⟨k, by omega⟩ = z ⟨k + 1, by omega⟩ ∧ z ⟨k + 1, by omega⟩ = z ⟨k + 2, by omega⟩) := by
    have hP1 : P1 = p' * P0 := by dsimp [p']; simp [mul_assoc]
    have hP2 : P2 = (R' * p') * P0 := by dsimp [R', p']; simp [mul_assoc]
    unfold paperMatchingArray matchingArray
    change (if P1 (z ⟨k + 1, by omega⟩) = p' (P0 (z ⟨k, by omega⟩)) ∧
               P2 (z ⟨k + 2, by omega⟩) = (R' * p') (P0 (z ⟨k, by omega⟩)) then (1 : ℝ) else 0) = 0 ↔ _
    split_ifs with hcond
    · constructor
      · intro h; norm_num at h
      · intro h
        have h1 : p' (P0 (z ⟨k + 1, by omega⟩)) = p' (P0 (z ⟨k, by omega⟩)) := by
          simpa [hP1] using hcond.1
        have h2 : R' (p' (P0 (z ⟨k + 2, by omega⟩))) = R' (p' (P0 (z ⟨k, by omega⟩))) := by
          simpa [hP2] using hcond.2
        have e01 : z ⟨k + 1, by omega⟩ = z ⟨k, by omega⟩ := P0.injective (p'.injective h1)
        have e02 : z ⟨k + 2, by omega⟩ = z ⟨k, by omega⟩ := P0.injective (p'.injective (R'.injective h2))
        exact absurd ⟨e01.symm, e01.trans e02.symm⟩ h
    · constructor
      · intro _ ⟨h01, h12⟩
        apply hcond
        constructor
        · rw [hP1, Equiv.Perm.mul_apply, h01]
        · rw [hP2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h12, ← h01]; rfl
      · intro _; rfl
  by_cases heq : z ⟨k, by omega⟩ = z ⟨k + 1, by omega⟩ ∧ z ⟨k + 1, by omega⟩ = z ⟨k + 2, by omega⟩
  · rw [if_pos heq]
    have hnn : 0 ≤ (if paperMatchingArray p' R' triple.1 triple.2.1 triple.2.2 = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    change ∑ v : Fin 4, insertionFail (fourTuple (paperMatchingArray p' R')
        (paperMatchingArray p' R') (paperMatchingArray p' R') (paperMatchingArray p' R')) v triple
      - 4 * exceptionalFraction p' triple ≥ 0
    linarith
  · rw [if_neg heq]
    have hm0 : paperMatchingArray p' R' triple.1 triple.2.1 triple.2.2 = 0 := hmatch.mpr heq
    rw [if_pos hm0] at hfc
    change ∑ v : Fin 4, insertionFail (fourTuple (paperMatchingArray p' R')
        (paperMatchingArray p' R') (paperMatchingArray p' R') (paperMatchingArray p' R')) v triple
      - 4 * exceptionalFraction p' triple ≥ 1
    linarith

theorem sum_fourSets_failCount_sub_excFrac_ge_nonconstant {m q : ℕ} (hm3 : 3 ≤ m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (z : Fin m → Fin q) :
    (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
      (failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z
        - excFrac (standardExceptional p) (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z))
      ≥ if LabelRowIsConstant z then (0 : ℝ) else 1 := by
  have hnn : ∀ I ∈ (fourSets m).attach,
      0 ≤ ∑ a : Fin 4,
        (failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z
          - excFrac (standardExceptional p) (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z) :=
    fun I _ => Finset.sum_nonneg (fun a _ => by
      linarith [excFrac_le_failCount (by omega : 0 < m) hgood hchain
        (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z])
  by_cases hc : LabelRowIsConstant z
  · rw [if_pos hc]; exact Finset.sum_nonneg hnn
  · rw [if_neg hc]
    have hex_diff : ∃ s : ℕ, ∃ hs : s + 1 < m, z ⟨s, by omega⟩ ≠ z ⟨s + 1, hs⟩ := by
      by_contra hall
      push Not at hall
      have hconst : ∀ s : Fin m, z s = z ⟨0, by omega⟩ := by
        intro ⟨s, hs⟩
        induction s with
        | zero => rfl
        | succ s ih => exact (hall s hs).symm.trans (ih (by omega))
      exact hc ⟨z ⟨0, by omega⟩, hconst⟩
    obtain ⟨s, hs, hne⟩ := hex_diff
    let k : ℕ := if s + 2 < m then s else s - 1
    have hk : k + 3 ≤ m := by dsimp [k]; split_ifs <;> omega
    let I0 : Finset (Fin (m + 1)) := Finset.univ.image (consecEmb k hk)
    have hI0_card : I0.card = 4 := by
      rw [Finset.card_image_of_injective _ (consecEmb k hk).injective]; simp
    have hI0_mem : I0 ∈ fourSets m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI0_card⟩
    have hord_eq : I0.orderEmbOfFin hI0_card = consecEmb k hk :=
      DFunLike.coe_injective
        (Finset.orderEmbOfFin_unique hI0_card
          (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (consecEmb k hk).strictMono).symm
    have hwin := sum_failCount_sub_excFrac_consecutive_ge hgood hchain k hk z
    have hnot_eq : ¬ (z ⟨k, by omega⟩ = z ⟨k + 1, by omega⟩ ∧ z ⟨k + 1, by omega⟩ = z ⟨k + 2, by omega⟩) := by
      intro ⟨h01, h12⟩
      by_cases hcond : s + 2 < m
      · have hk_eq : k = s := if_pos hcond
        have e1 : z ⟨s, by omega⟩ = z ⟨k, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
        have e2 : z ⟨s + 1, hs⟩ = z ⟨k + 1, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
        exact hne (e1.trans (h01.trans e2.symm))
      · have hk_eq : k = s - 1 := if_neg hcond
        have e1 : z ⟨s, by omega⟩ = z ⟨k + 1, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
        have e2 : z ⟨s + 1, hs⟩ = z ⟨k + 2, by omega⟩ := congrArg z (Fin.ext (by dsimp; omega))
        exact hne (e1.trans (h12.trans e2.symm))
    rw [if_neg hnot_eq] at hwin
    have hsingle := Finset.single_le_sum hnn (Finset.mem_attach (fourSets m) ⟨I0, hI0_mem⟩)
    rw [hord_eq] at hsingle
    linarith

/-! ## Section 6: Symmetry of `excFrac` and main four-cycles theorem -/

theorem sum_fourSets_excFrac_eq {m q : ℕ}
    (E : Finset (Fin q)) (z : Fin m → Fin q) :
    (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
      excFrac E (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
      = ((Nat.choose (m - 1) 2 * (m + 1) : ℕ) : ℝ) / 3 *
          (∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0) := by
  let ind : Fin m → ℝ := fun s => if z s ∈ E then (1 : ℝ) else 0
  have h1 : (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
        excFrac E (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
      = (∑ I ∈ fourSets m, ∑ x ∈ I, ∑ y ∈ I.erase x,
          if h : x ≠ y then ind (layerAt x y h) else 0) / 3 := by
    rw [Finset.sum_div]
    rw [← Finset.sum_attach (fourSets m) (fun I =>
      (∑ x ∈ I, ∑ y ∈ I.erase x, if h : x ≠ y then ind (layerAt x y h) else 0) / 3)]
    apply Finset.sum_congr rfl; intro I _
    rw [Finset.sum_div]
    let u := I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2
    have hI_bij : ∀ (g : Fin (m + 1) → ℝ),
        (∑ a : Fin 4, g (u a)) = ∑ x ∈ I.val, g x := by
      intro g
      refine Finset.sum_bij (fun (a : Fin 4) _ => u a) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.orderEmbOfFin_mem I.val _ a
      · intro _ _ _ _ h; exact u.injective h
      · intro x hx
        have hr := Finset.range_orderEmbOfFin I.val (Finset.mem_powersetCard.mp I.prop).2
        have hmem : x ∈ Set.range u := by rw [hr]; exact hx
        obtain ⟨a, ha⟩ := hmem
        exact ⟨a, Finset.mem_univ _, ha⟩
      · intro _ _; rfl
    rw [← hI_bij]
    apply Finset.sum_congr rfl; intro a _
    unfold excFrac
    congr 1
    refine Finset.sum_bij (fun (b : {x // x ∈ Finset.univ.erase a}) _ => u b.val) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_erase.mpr ⟨u.injective.ne (Finset.mem_erase.mp b.prop).1,
        Finset.orderEmbOfFin_mem I.val _ b.val⟩
    · intro b1 _ b2 _ h; exact Subtype.ext (u.injective h)
    · intro y hy
      have hyne : y ≠ u a := (Finset.mem_erase.mp hy).1
      have hyI : y ∈ I.val := (Finset.mem_erase.mp hy).2
      have hr := Finset.range_orderEmbOfFin I.val (Finset.mem_powersetCard.mp I.prop).2
      have hmem : y ∈ Set.range u := by rw [hr]; exact hyI
      obtain ⟨b, hb⟩ := hmem
      exact ⟨⟨b, Finset.mem_erase.mpr ⟨fun h => hyne (by rw [← hb, h]), Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, hb⟩
    · intro b _
      have hne : u a ≠ u b.val := u.injective.ne (Finset.mem_erase.mp b.prop).1.symm
      rw [dite_eq_left hne]
  rw [h1]
  have hswap : (∑ I ∈ fourSets m, ∑ x ∈ I, ∑ y ∈ I.erase x,
        if h : x ≠ y then ind (layerAt x y h) else 0)
      = ∑ x : Fin (m + 1), ∑ y ∈ Finset.univ.erase x,
          ((fourSets m).filter (fun I => x ∈ I ∧ y ∈ I)).card *
            (if h : x ≠ y then ind (layerAt x y h) else 0) := by
    have hL : ∀ I ∈ fourSets m,
        (∑ x ∈ I, ∑ y ∈ I.erase x, if h : x ≠ y then ind (layerAt x y h) else 0)
          = ∑ x : Fin (m + 1), ∑ y ∈ Finset.univ.erase x,
              if x ∈ I ∧ y ∈ I then (if h : x ≠ y then ind (layerAt x y h) else 0) else 0 := by
      intro I _
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · apply Finset.sum_congr rfl; intro x hx
        rw [← Finset.sum_subset (Finset.erase_subset_erase x (Finset.subset_univ I))]
        · apply Finset.sum_congr rfl; intro y hy
          rw [if_pos ⟨hx, (Finset.mem_erase.mp hy).2⟩]
        · intro y hy hnot
          have : y ∉ I := fun h => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, h⟩)
          simp [this]
      · intro x _ hx
        apply Finset.sum_eq_zero; intro y _; simp [hx]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcnt : ∀ (x y : Fin (m + 1)), y ≠ x →
      ((fourSets m).filter (fun I => x ∈ I ∧ y ∈ I)).card = Nat.choose (m - 1) 2 := by
    intro x y hyx
    let rest : Finset (Fin (m + 1)) := (Finset.univ.erase x).erase y
    have hrest_card : rest.card = m - 1 := by
      have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbij : ((fourSets m).filter (fun I => x ∈ I ∧ y ∈ I)).card
        = (rest.powersetCard 2).card := by
      symm
      refine Finset.card_bij (fun J _ => insert x (insert y J)) ?_ ?_ ?_
      · intro J hJ
        have hJsub : J ⊆ rest := (Finset.mem_powersetCard.mp hJ).1
        have hJcard : J.card = 2 := (Finset.mem_powersetCard.mp hJ).2
        have hxJ : x ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hJsub h)).2).1 rfl
        have hyJ : y ∉ J := fun h => (Finset.mem_erase.mp (hJsub h)).1 rfl
        have hcard4 : (insert x (insert y J)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hxJ]),
            Finset.card_insert_of_notMem hyJ, hJcard]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard4⟩,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · intro J1 hJ1 J2 hJ2 heq
        have h1sub : J1 ⊆ rest := (Finset.mem_powersetCard.mp hJ1).1
        have h2sub : J2 ⊆ rest := (Finset.mem_powersetCard.mp hJ2).1
        ext t
        constructor
        · intro ht
          have htx : t ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp (h1sub ht)).2).1
          have hty : t ≠ y := (Finset.mem_erase.mp (h1sub ht)).1
          have hmem : t ∈ insert x (insert y J2) := by
            rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
          simpa [htx, hty] using hmem
        · intro ht
          have htx : t ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp (h2sub ht)).2).1
          have hty : t ≠ y := (Finset.mem_erase.mp (h2sub ht)).1
          have hmem : t ∈ insert x (insert y J1) := by
            rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
          simpa [htx, hty] using hmem
      · intro I hI
        have hIcard : I.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
        have hxI : x ∈ I := (Finset.mem_filter.mp hI).2.1
        have hyI : y ∈ I := (Finset.mem_filter.mp hI).2.2
        refine ⟨(I.erase x).erase y, ?_, ?_⟩
        · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro t ht
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1,
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1,
                Finset.mem_univ _⟩⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hyI⟩),
              Finset.card_erase_of_mem hxI, hIcard]
        · ext t
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases htx : t = x
          · subst htx; simp [hxI]
          · by_cases hty : t = y
            · subst hty; simp [hyI]
            · simp [htx, hty]
    rw [hbij, Finset.card_powersetCard, hrest_card]
  have hlayer_sum : ∀ x : Fin (m + 1),
      (∑ y ∈ Finset.univ.erase x, if h : x ≠ y then ind (layerAt x y h) else 0)
        = ∑ s : Fin m, ind s := by
    intro x
    refine Finset.sum_bij (fun (y : Fin (m + 1)) hy => layerAt x y (Finset.mem_erase.mp hy).1.symm)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y1 hy1 y2 hy2 heq
      exact layerAt_injective x y1 y2 (Finset.mem_erase.mp hy1).1.symm (Finset.mem_erase.mp hy2).1.symm heq
    · intro s _
      obtain ⟨y, hy, hsy⟩ := layerAt_surjective x s
      exact ⟨y, Finset.mem_erase.mpr ⟨hy.symm, Finset.mem_univ _⟩, hsy⟩
    · intro y hy
      rw [dite_eq_left (Finset.mem_erase.mp hy).1.symm]
  rw [hswap]
  have hfinal : (∑ x : Fin (m + 1), ∑ y ∈ Finset.univ.erase x,
        ((fourSets m).filter (fun I => x ∈ I ∧ y ∈ I)).card *
          (if h : x ≠ y then ind (layerAt x y h) else 0))
      = ((Nat.choose (m - 1) 2 * (m + 1) : ℕ) : ℝ) * (∑ s : Fin m, ind s) := by
    have hinner : ∀ x : Fin (m + 1),
        (∑ y ∈ Finset.univ.erase x,
          ((fourSets m).filter (fun I => x ∈ I ∧ y ∈ I)).card *
            (if h : x ≠ y then ind (layerAt x y h) else 0))
        = (Nat.choose (m - 1) 2 : ℝ) * (∑ s : Fin m, ind s) := by
      intro x
      rw [← hlayer_sum x, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y hy
      rw [hcnt x y (Finset.mem_erase.mp hy).1]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hfinal]; ring

theorem sum_delta_mul_sum_excFrac_eq_zero {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (E : Finset (Fin q)) :
    let w := averageLabelMarginal μ
    let ν := constantRowLaw (m := m) w
    (∑ z : Fin m → Fin q, (μ z - ν z) *
      (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
        excFrac E (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)) = 0 := by
  intro w ν
  simp_rw [sum_fourSets_excFrac_eq E]
  have hfac : ∀ z : Fin m → Fin q,
      (μ z - ν z) * (((Nat.choose (m - 1) 2 * (m + 1) : ℕ) : ℝ) / 3 *
          ∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0)
        = (((Nat.choose (m - 1) 2 * (m + 1) : ℕ) : ℝ) / 3) *
          ((μ z - ν z) * ∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0) :=
    fun z => by ring
  simp_rw [hfac, ← Finset.mul_sum]
  suffices hzero : (∑ z : Fin m → Fin q,
      (μ z - ν z) * ∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0) = 0 by
    rw [hzero, mul_zero]
  have hmu_sum : (∑ z : Fin m → Fin q, μ z * ∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0)
      = (m : ℝ) * ∑ a ∈ E, w a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ s : Fin m,
        (∑ z : Fin m → Fin q, μ z * if z s ∈ E then (1 : ℝ) else 0)
          = ∑ a ∈ E, labelMarginal μ s a := by
      intro s
      unfold labelMarginal
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      by_cases hzs : z s ∈ E <;> simp [hzs]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    dsimp [w, averageLabelMarginal]
    have hmpos : (m : ℝ) ≠ 0 := by positivity
    apply Finset.sum_congr rfl; intro a _
    rw [show (m : ℝ) * ((m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a)
        = ∑ s : Fin m, labelMarginal μ s a by field_simp]
  have hnu_sum : (∑ z : Fin m → Fin q, ν z * ∑ s : Fin m, if z s ∈ E then (1 : ℝ) else 0)
      = (m : ℝ) * ∑ a ∈ E, w a := by
    rw [sum_constantRowLaw_mul hm w]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (∑ a : Fin q, w a * ((m : ℝ) * if a ∈ E then (1 : ℝ) else 0))
        = (m : ℝ) * ∑ a : Fin q, if a ∈ E then w a else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      split_ifs <;> ring
    rw [this, ← Finset.sum_filter]
    congr 1; apply Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, hmu_sum, hnu_sum, sub_self]

/-- **Main Theorem of Step 5**: Upper bound on the total four-cycle change
`∑_{C ∈ fourCycles (m+1)} (p_μ(C) - p_{ν₀}(C))`. -/
theorem sum_fourCycles_sub_nu0_le {m q : ℕ} (hm3 : 3 ≤ m) (hq5 : 5 ≤ q)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    let E := standardExceptional p
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let R := nonconstantRowMass μ
    let M := (1 + Real.sqrt C) * (q : ℝ)⁻¹
    let N4 : ℝ := ((fourCycles (m + 1)).card : ℝ)
    let KX : ℝ := N4 * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2) / (m : ℝ))
    let K4 : ℝ := (fourSets m).card * 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C)
    (∑ G ∈ fourCycles (m + 1),
      (rowGaugeBadProb P μ G - rowGaugeBadProb P (constantRowLaw (m := m) v) G))
      ≤ -((q : ℝ)⁻¹) ^ 3 * R
        + K4 * ((q : ℝ)⁻¹) ^ 4 * R
        + N4 * (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R
        + KX * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E := by
  intro E w v R M N4 KX K4
  let ν := constantRowLaw (m := m) w
  have hm : 0 < m := by omega
  have hq1 : 1 ≤ q := by omega
  have hEcard : E.card = 3 := exceptionalSet_card_of_goodMatchingLaw hgood
  have hE : E.Nonempty := Finset.card_pos.mp (by omega)
  have hEc : (Finset.univ \ E).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hEcard]
    omega
  have hmem_I : ∀ (I : {I // I ∈ fourSets m}), I.val.card = 4 :=
    fun I => (Finset.mem_powersetCard.mp I.prop).2
  have hw0 : ∀ x, 0 ≤ w x := fun x => hμ.averageLabelMarginal_nonneg x
  have hw1 : (∑ x, w x) = 1 := hμ.averageLabelMarginal_sum hm
  have hν : IsLabelLaw ν := isLabelLaw_constantRowLaw hw0 hw1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hwM : ∀ x, w x ≤ M := by
    intro x
    have hu := (abs_le.mp (abs_averageLabelMarginal_sub_uniform_le_of_dev hm hC0 hq1 hdev x)).2
    have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hqpos (by nlinarith)
    dsimp [M]; nlinarith [Real.sqrt_nonneg C, hinv]
  have hL1 : ∑ z : Fin m → Fin q, |μ z - ν z| ≤ 2 * R :=
    labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hR0 : 0 ≤ R := hμ.nonconstantRowMass_nonneg
  have hPfam := standardTemplateFamily_of_standardTemplateChain hm hgood hchain
  have hsplit : (∑ G ∈ fourCycles (m + 1),
        (rowGaugeBadProb P μ G - rowGaugeBadProb P (constantRowLaw (m := m) v) G))
      = (∑ G ∈ fourCycles (m + 1), (rowGaugeBadProb P μ G - rowGaugeBadProb P ν G))
        + (∑ G ∈ fourCycles (m + 1), (rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro G _; ring
  rw [hsplit]
  have hdiag : (∑ G ∈ fourCycles (m + 1),
        (rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G))
      ≤ KX * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E := by
    let A : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1) * (Real.sqrt C + 1) ^ (m + 1 - 2)
    have hterm : ∀ G ∈ fourCycles (m + 1),
        rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G
          ≤ (A / (m : ℝ)) * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E := by
      intro G hG
      have h4c := mem_fourCycles.mp hG
      have hEdge : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h4c.ncard_edgeSet_eq_four]; omega)
      have hb := rowGaugeBadProb_cyclic_comparison_X0 hμ hm hq1 hC0 E hE hEc hdev
        hgood rfl P hPfam hEdge
      rw [h4c.graphRank_eq_three] at hb
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G
          ≤ |rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G| := le_abs_self _
      have h2 : (m : ℝ) * |rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G|
          ≤ A * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E := hb
      refine le_trans h1 ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmpos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2
    calc
      (∑ G ∈ fourCycles (m + 1),
            (rowGaugeBadProb P ν G - rowGaugeBadProb P (constantRowLaw (m := m) v) G))
          ≤ ∑ _G ∈ fourCycles (m + 1), ((A / (m : ℝ)) * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E) :=
            Finset.sum_le_sum hterm
      _ = KX * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp [KX, N4, A]; ring
  have hmunu : (∑ G ∈ fourCycles (m + 1), (rowGaugeBadProb P μ G - rowGaugeBadProb P ν G))
      ≤ -((q : ℝ)⁻¹) ^ 3 * R
        + K4 * ((q : ℝ)⁻¹) ^ 4 * R
        + N4 * (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R := by
    rw [sum_fourCycles_eq_sum_fourSets m (fun G => rowGaugeBadProb P μ G - rowGaugeBadProb P ν G)]
    have hcard_N4 : (fourSets m).card * 3 = (fourCycles (m + 1)).card := by
      have h1 := sum_fourCycles_eq_sum_fourSets m (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
        Finset.card_attach] at h1
      exact_mod_cast h1.symm
    have hexp : ∀ (I : {I // I ∈ fourSets m}),
        (∑ t : Fin 3, (rowGaugeBadProb P μ (cycleOn4 (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) t)
            - rowGaugeBadProb P ν (cycleOn4 (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) t)))
          ≤ -((q : ℝ)⁻¹) ^ 3 *
              (∑ z : Fin m → Fin q, (μ z - ν z) *
                ∑ a : Fin 4, failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
            + 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * R)
            + 3 * ((64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R) := by
      intro I
      let u := I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2
      have hsub_eq : ∀ t : Fin 3,
          rowGaugeBadProb P μ (cycleOn4 u t) - rowGaugeBadProb P ν (cycleOn4 u t)
            = (∑ a : Fin 4, subsetTerm P u t μ ν {a})
              + (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card),
                  subsetTerm P u t μ ν S) :=
        fun t => rowGaugeBadProb_cycleOn4_sub_eq P hμ hν u t
      rw [Finset.sum_congr rfl (fun t _ => hsub_eq t)]
      rw [Finset.sum_add_distrib]
      have hlin : (∑ t : Fin 3, ∑ a : Fin 4, subsetTerm P u t μ ν {a})
          ≤ -((q : ℝ)⁻¹) ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * ∑ a : Fin 4, failCount P u a z)
            + 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * R) := by
        rw [Finset.sum_comm]
        calc
          (∑ a : Fin 4, ∑ t : Fin 3, subsetTerm P u t μ ν {a})
              ≤ ∑ a : Fin 4,
                  (-((q : ℝ)⁻¹) ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * failCount P u a z)
                    + 18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * R) :=
                Finset.sum_le_sum (fun a _ => sum_t_subsetTerm_singleton_le hm hq1 P u a hμ hC0 hdev)
          _ = -((q : ℝ)⁻¹) ^ 3 * (∑ z : Fin m → Fin q, (μ z - ν z) * ∑ a : Fin 4, failCount P u a z)
                + 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * R) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                simp_rw [Finset.mul_sum]
                ring
      have hhi : (∑ t : Fin 3,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card),
              subsetTerm P u t μ ν S)
          ≤ 3 * ((64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R) := by
        calc
          _ ≤ ∑ _t : Fin 3, ((64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R) :=
                Finset.sum_le_sum (fun t _ => le_trans (le_abs_self _)
                  (abs_sum_highTerms_cycleOn4_le hm P u t μ w hM0 hR0 hw0 hwM hL1))
          _ = 3 * ((64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      linarith
    have hmain_int : (∑ z : Fin m → Fin q, (μ z - ν z) *
          (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
            failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)) ≥ R := by
      let F : (Fin m → Fin q) → ℝ := fun z =>
        ∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
          (failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z
            - excFrac E (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
      have hexc0 := sum_delta_mul_sum_excFrac_eq_zero hm E (μ := μ)
      have hdiff_eq : (∑ z : Fin m → Fin q, (μ z - ν z) *
            (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
              failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z))
          = ∑ z : Fin m → Fin q, (μ z - ν z) * F z := by
        have hF : ∀ z, F z = (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
              failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
            - (∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
              excFrac E (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z) := by
          intro z; dsimp [F]; simp_rw [Finset.sum_sub_distrib]
        simp_rw [hF, mul_sub]
        rw [Finset.sum_sub_distrib, hexc0, sub_zero]
      rw [hdiff_eq]
      have hF_const : ∀ z : Fin m → Fin q, LabelRowIsConstant z → F z = 0 := by
        intro z ⟨c, hc⟩
        have hz : z = fun _ => c := funext hc
        subst hz
        dsimp [F]
        apply Finset.sum_eq_zero; intro I _
        apply Finset.sum_eq_zero; intro a _
        rw [failCount_constantRow_eq_excFrac hm hgood hchain _ a c, sub_self]
      have hnu_zero : (∑ z : Fin m → Fin q, ν z * F z) = 0 := by
        apply Finset.sum_eq_zero; intro z _
        by_cases hc : LabelRowIsConstant z
        · rw [hF_const z hc, mul_zero]
        · dsimp only [ν]; rw [constantRowLaw_eq_zero_of_not_const w hc, zero_mul]
      have hmu_ge : (∑ z : Fin m → Fin q, μ z * F z) ≥ R := by
        dsimp [R, nonconstantRowMass]
        apply Finset.sum_le_sum; intro z _
        have hFz := sum_fourSets_failCount_sub_excFrac_ge_nonconstant hm3 hgood hchain z
        by_cases hc : LabelRowIsConstant z
        · rw [if_pos hc, hF_const z hc, mul_zero]
        · rw [if_neg hc] at hFz ⊢
          nlinarith [hμ.1 z]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hnu_zero, sub_zero]
      exact hmu_ge
    calc
      (∑ I ∈ (fourSets m).attach, ∑ t : Fin 3,
            (rowGaugeBadProb P μ (cycleOn4 (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) t)
              - rowGaugeBadProb P ν (cycleOn4 (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) t)))
          ≤ ∑ I ∈ (fourSets m).attach,
              (-((q : ℝ)⁻¹) ^ 3 *
                  (∑ z : Fin m → Fin q, (μ z - ν z) *
                    ∑ a : Fin 4, failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
                + 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C * ((q : ℝ)⁻¹) ^ 4 * R)
                + 3 * ((64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R)) :=
            Finset.sum_le_sum (fun I _ => hexp I)
      _ = -((q : ℝ)⁻¹) ^ 3 *
            (∑ z : Fin m → Fin q, (μ z - ν z) *
              ∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
                failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
          + K4 * ((q : ℝ)⁻¹) ^ 4 * R
          + N4 * (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_comm, Finset.sum_const, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
              nsmul_eq_mul]
            simp_rw [Finset.mul_sum]
            have hN4_eq : ((fourSets m).card : ℝ) * 3 = N4 := by
              dsimp [N4]; exact_mod_cast hcard_N4
            dsimp [K4]
            rw [← hN4_eq]; ring
      _ ≤ -((q : ℝ)⁻¹) ^ 3 * R
          + K4 * ((q : ℝ)⁻¹) ^ 4 * R
          + N4 * (64 * M ^ 2 * R + 128 * M * R ^ 2 + 256 * R ^ 3) * R := by
            have : -((q : ℝ)⁻¹) ^ 3 *
                  (∑ z : Fin m → Fin q, (μ z - ν z) *
                    ∑ I ∈ (fourSets m).attach, ∑ a : Fin 4,
                      failCount P (I.val.orderEmbOfFin (Finset.mem_powersetCard.mp I.prop).2) a z)
                ≤ -((q : ℝ)⁻¹) ^ 3 * R := by nlinarith [show 0 ≤ ((q : ℝ)⁻¹) ^ 3 by positivity]
            linarith
  linarith

end UniformTuran
