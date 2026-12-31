import MathPaper.UniformTuran.OddCount
import MathPaper.UniformTuran.Weighted
import MathPaper.UniformTuran.CountingRecurrence
import Mathlib.Data.Nat.Choose.Sum

/-!
# The odd construction of Section 2.2

For odd `q > 3` the colour set is identified with `Fin 3 ⊕ Fin (q - 3)`:
three exceptional labels `E` carrying a three-cycle, and `q - 3` ordinary
labels carrying a fixed-point-free involution.  This file defines the
permutation and the label maps, and proves that the weighted density of the
resulting palette is `G_k(q, x)`.
-/

namespace UniformTuran

open Finset

/-- The colour type of the odd construction: three exceptional labels and
`q - 3` ordinary labels. -/
abbrev OddColor (q : ℕ) := Fin 3 ⊕ Fin (q - 3)

/-- A bijection between `OddColor q` and `Fin q` (when `q ≥ 3`). -/
noncomputable def oddEquiv (q : ℕ) (hq : 3 ≤ q) : OddColor q ≃ Fin q :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega)

/-- The permutation `p` of the odd construction: the three-cycle `pc3` on the
three exceptional labels, and `Fin.rev` (a fixed-point-free involution) on the
ordinary labels. -/
def oddPerm (q : ℕ) : OddColor q → OddColor q := Sum.map pc3 Fin.rev

/-- The inverse permutation of `oddPerm`. -/
def oddPermInv (q : ℕ) : OddColor q → OddColor q := Sum.map p3 Fin.rev

@[simp] lemma oddPerm_inl (q : ℕ) (x : Fin 3) :
    oddPerm q (Sum.inl x) = Sum.inl (pc3 x) := rfl

@[simp] lemma oddPerm_inr (q : ℕ) (y : Fin (q - 3)) :
    oddPerm q (Sum.inr y) = Sum.inr (Fin.rev y) := rfl

@[simp] lemma oddPermInv_inl (q : ℕ) (x : Fin 3) :
    oddPermInv q (Sum.inl x) = Sum.inl (p3 x) := rfl

@[simp] lemma oddPermInv_inr (q : ℕ) (y : Fin (q - 3)) :
    oddPermInv q (Sum.inr y) = Sum.inr (Fin.rev y) := rfl

lemma pc3_p3 (x : Fin 3) : pc3 (p3 x) = x := by
  fin_cases x <;> rfl

lemma oddPermInv_left (q : ℕ) : Function.LeftInverse (oddPermInv q) (oddPerm q) := by
  intro x
  rcases x with x | y
  · simp [p3_pc3]
  · simp only [oddPerm_inr, oddPermInv_inr, Fin.rev_rev]

lemma oddPermInv_right (q : ℕ) : Function.RightInverse (oddPermInv q) (oddPerm q) := by
  intro x
  rcases x with x | y
  · simp [pc3_p3]
  · simp only [oddPerm_inr, oddPermInv_inr, Fin.rev_rev]

lemma oddPerm_bijective (q : ℕ) : Function.Bijective (oddPerm q) :=
  ⟨(oddPermInv_left q).injective, (oddPermInv_right q).surjective⟩

lemma oddPerm_injective (q : ℕ) : Function.Injective (oddPerm q) :=
  (oddPerm_bijective q).1

lemma oddPermInv_injective (q : ℕ) : Function.Injective (oddPermInv q) := by
  intro x y h
  have h1 := congrArg (oddPerm q) h
  rw [oddPermInv_right q x, oddPermInv_right q y] at h1
  exact h1

/-- The inverse iterate: `(oddPermInv)^[n]` is the inverse of `(oddPerm)^[n]`. -/
lemma oddPermInv_iterate_left (q : ℕ) (n : ℕ) :
    Function.LeftInverse ((oddPermInv q)^[n]) ((oddPerm q)^[n]) :=
  (oddPermInv_left q).iterate n

lemma oddPermInv_iterate_right (q : ℕ) (n : ℕ) :
    Function.RightInverse ((oddPermInv q)^[n]) ((oddPerm q)^[n]) :=
  (oddPermInv_right q).iterate n

/-- The label-map palette of the odd construction. -/
noncomputable def oddLabelPalette (k q : ℕ) (hq : 3 ≤ q) : Palette k (OddColor q) :=
  labelPalette k q (fun s z => oddEquiv q hq ((oddPerm q)^[s] z))

@[simp] lemma oddLabelPalette_allowed (k q : ℕ) (hq : 3 ≤ q) :
    (oddLabelPalette k q hq).allowed
      = labelAllowed k q (fun s z => oddEquiv q hq ((oddPerm q)^[s] z)) := rfl


/-- Coordinate change from a label word `c` to the `p⁻¹`-avoiding word
`y_i = (oddPermInv)^[i] (c i)`. -/
noncomputable def oddToAvoid {k : ℕ} (q : ℕ) (c : Fin k → OddColor q) :
    Fin k → OddColor q :=
  fun i => (oddPermInv q)^[i.val] (c i)

/-- The inverse coordinate change: `c_i = (oddPerm)^[i] (y i)`. -/
noncomputable def oddFromAvoid {k : ℕ} (q : ℕ) (y : Fin k → OddColor q) :
    Fin k → OddColor q :=
  fun i => (oddPerm q)^[i.val] (y i)

lemma oddFromAvoid_oddToAvoid {k : ℕ} (q : ℕ) (c : Fin k → OddColor q) :
    oddFromAvoid q (oddToAvoid q c) = c := by
  funext i
  simp only [oddFromAvoid, oddToAvoid]
  exact oddPermInv_iterate_right q i.val (c i)

lemma oddToAvoid_oddFromAvoid {k : ℕ} (q : ℕ) (y : Fin k → OddColor q) :
    oddToAvoid q (oddFromAvoid q y) = y := by
  funext i
  simp only [oddFromAvoid, oddToAvoid]
  exact oddPermInv_iterate_left q i.val (y i)

lemma oddToAvoid_injective {k : ℕ} (q : ℕ) : Function.Injective (oddToAvoid (k := k) q) := by
  intro c1 c2 h
  have := congrArg (oddFromAvoid q) h
  simpa [oddFromAvoid_oddToAvoid] using this

lemma oddFromAvoid_injective {k : ℕ} (q : ℕ) : Function.Injective (oddFromAvoid (k := k) q) := by
  intro c1 c2 h
  have := congrArg (oddToAvoid q) h
  simpa [oddToAvoid_oddFromAvoid] using this

private lemma odd_iterate_shift {α : Type*} (f : α → α) (m n : ℕ) (x : α) :
    f^[m] (f^[n] x) = f^[m + n] x :=
  (Function.iterate_add_apply f m n x).symm

/-- The label-map condition of the odd construction is equivalent to the
`oddPermInv`-avoiding condition for the coordinate-changed word. -/
lemma mem_labelAllowed_odd_iff {k : ℕ} {q : ℕ} (hq : 3 ≤ q) (c : Fin k → OddColor q) :
    c ∈ labelAllowed k q (fun s z => oddEquiv q hq ((oddPerm q)^[s] z)) ↔
      PAvoid (oddPermInv q) (oddToAvoid q c) := by
  rw [mem_labelAllowed]
  have hy : ∀ i : Fin k, c i = (oddPerm q)^[i.val] (oddToAvoid q c i) := by
    intro i
    simp only [oddToAvoid]
    exact (oddPermInv_iterate_right q i.val (c i)).symm
  have hiff : ∀ i j : Fin k, i.val < j.val →
      (oddEquiv q hq ((oddPerm q)^[j.val - 1] (c i)) ≠
          oddEquiv q hq ((oddPerm q)^[i.val] (c j)) ↔
        oddToAvoid q c j ≠ oddPermInv q (oddToAvoid q c i)) := by
    intro i j hij
    rw [(oddEquiv q hq).injective.ne_iff]
    have hleft : (oddPerm q)^[j.val - 1] (c i) =
        (oddPerm q)^[j.val - 1 + i.val] (oddToAvoid q c i) := by
      rw [hy i]
      exact odd_iterate_shift (oddPerm q) (j.val - 1) i.val _
    have hright : (oddPerm q)^[i.val] (c j) =
        (oddPerm q)^[i.val + j.val] (oddToAvoid q c j) := by
      rw [hy j]
      exact odd_iterate_shift (oddPerm q) i.val j.val _
    rw [hleft, hright]
    have hsum : i.val + j.val = (j.val - 1 + i.val) + 1 := by omega
    have hshift : (oddPerm q)^[i.val + j.val] (oddToAvoid q c j) =
        (oddPerm q)^[j.val - 1 + i.val] (oddPerm q (oddToAvoid q c j)) := by
      rw [hsum, Function.iterate_succ_apply]
    rw [hshift]
    have hinj : Function.Injective ((oddPerm q)^[j.val - 1 + i.val]) :=
      Function.Injective.iterate (oddPerm_injective q) _
    rw [hinj.ne_iff]
    constructor
    · intro hne hyj
      apply hne
      rw [hyj, oddPermInv_right]
    · intro hne hyi
      apply hne
      have h := congrArg (oddPermInv q) hyi
      rw [oddPermInv_left q (oddToAvoid q c j)] at h
      exact h.symm
  constructor
  · intro h i j hij
    exact (hiff i j hij).mp (h i j hij)
  · intro h i j hij
    exact (hiff i j hij).mpr (h i j hij)


section Combine

variable {k q : ℕ}

/-- The set of positions where a word takes a value in the exceptional part `E`. -/
noncomputable def supportE (y : Fin k → OddColor q) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : Fin 3, y i = Sum.inl x)

lemma mem_supportE {y : Fin k → OddColor q} {i : Fin k} :
    i ∈ supportE y ↔ ∃ x : Fin 3, y i = Sum.inl x := by
  classical
  simp [supportE]

lemma card_compl_fin (S : Finset (Fin k)) :
    (Sᶜ : Finset (Fin k)).card = k - S.card := by
  have h := Finset.card_compl S
  simp at h
  omega

/-- Assemble a word of length `k` on `OddColor q` from a set `S` of exceptional
positions, a word `u` of length `|S|` over `E`, and a word `v` of length
`k - |S|` over `O`. -/
noncomputable def combineWord (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) : Fin k → OddColor q := by
  classical
  exact fun i =>
    if hi : i ∈ S then
      Sum.inl (u ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩))
    else
      Sum.inr (v ((Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨i, by simpa using hi⟩))

lemma combineWord_mem_left (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) {i : Fin k} (hi : i ∈ S) :
    combineWord S u v i = Sum.inl (u ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := by
  classical
  simp [combineWord, hi]

lemma combineWord_not_mem (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) {i : Fin k} (hi : i ∉ S) :
    combineWord S u v i =
      Sum.inr (v ((Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨i, by simpa using hi⟩)) := by
  classical
  simp [combineWord, hi]

lemma supportE_combineWord (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) :
    supportE (combineWord S u v) = S := by
  classical
  ext i
  rw [mem_supportE]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hi
    rw [combineWord_not_mem S u v hi] at hx
    exact absurd hx (by simp)
  · intro hi
    refine ⟨u ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩), ?_⟩
    exact combineWord_mem_left S u v hi

lemma orderEmb_combineWord_mem (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) (t : Fin S.card) :
    combineWord S u v (S.orderEmbOfFin rfl t) = Sum.inl (u t) := by
  classical
  have hmem : S.orderEmbOfFin rfl t ∈ S := Finset.orderEmbOfFin_mem S rfl t
  rw [combineWord_mem_left S u v hmem]
  have h : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl t, hmem⟩ = t := by
    have h1 : S.orderIsoOfFin rfl t = ⟨S.orderEmbOfFin rfl t, hmem⟩ := rfl
    rw [← h1]
    exact (S.orderIsoOfFin rfl).symm_apply_apply t
  rw [h]

lemma orderEmb_combineWord_not_mem (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) (t : Fin (k - S.card)) :
    combineWord S u v (Sᶜ.orderEmbOfFin (card_compl_fin S) t) = Sum.inr (v t) := by
  classical
  let x : Fin k := Sᶜ.orderEmbOfFin (card_compl_fin S) t
  have hmem : x ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ (card_compl_fin S) t
  have hnot : x ∉ S := Finset.mem_compl.mp hmem
  have hxS : x ∈ (Sᶜ : Finset (Fin k)) := hmem
  change combineWord S u v x = _
  rw [combineWord_not_mem S u v hnot]
  have h : (Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨x, hxS⟩ = t := by
    have h1 : Sᶜ.orderIsoOfFin (card_compl_fin S) t = ⟨x, hxS⟩ := rfl
    rw [← h1]
    exact (Sᶜ.orderIsoOfFin (card_compl_fin S)).symm_apply_apply t
  rw [h]

/-- The avoiding condition for the assembled word is equivalent to the avoiding
conditions on the two component words. -/
lemma pAvoid_combineWord_iff (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) :
    PAvoid (oddPermInv q) (combineWord S u v) ↔
      PAvoid p3 u ∧ PAvoid Fin.rev v := by
  classical
  constructor
  · rintro h
    constructor
    · intro s t hst
      have hpos : S.orderEmbOfFin rfl s < S.orderEmbOfFin rfl t :=
        (S.orderEmbOfFin rfl).strictMono hst
      have hne := h _ _ hpos
      rw [orderEmb_combineWord_mem, orderEmb_combineWord_mem] at hne
      simpa [oddPermInv_inl] using hne
    · intro s t hst
      have hpos : Sᶜ.orderEmbOfFin (card_compl_fin S) s < Sᶜ.orderEmbOfFin (card_compl_fin S) t :=
        (Sᶜ.orderEmbOfFin (card_compl_fin S)).strictMono hst
      have hne := h _ _ hpos
      rw [orderEmb_combineWord_not_mem, orderEmb_combineWord_not_mem] at hne
      simpa [oddPermInv_inr] using hne
  · rintro ⟨hu, hv⟩ i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · -- both in S
      let s : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
      let t : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have hsi : S.orderEmbOfFin rfl s = i := by
        have h1 := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        exact h1
      have htj : S.orderEmbOfFin rfl t = j := by
        have h1 := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
        exact h1
      have hst : s < t := by
        have hlt : S.orderEmbOfFin rfl s < S.orderEmbOfFin rfl t := by rw [hsi, htj]; exact hij
        exact (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt
      have hne := hu s t hst
      rw [← hsi, ← htj]
      rw [orderEmb_combineWord_mem, orderEmb_combineWord_mem]
      simpa [oddPermInv_inl] using hne
    · -- i in S, j not in S
      rw [combineWord_mem_left S u v hi, combineWord_not_mem S u v hj]
      simp
    · -- i not in S, j in S
      rw [combineWord_mem_left S u v hj, combineWord_not_mem S u v hi]
      simp
    · -- both not in S
      let s : Fin (k - S.card) := (Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨i, by simpa using hi⟩
      let t : Fin (k - S.card) := (Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨j, by simpa using hj⟩
      have hsi : Sᶜ.orderEmbOfFin (card_compl_fin S) s = i := by
        have h1 := congrArg Subtype.val
          ((Sᶜ.orderIsoOfFin (card_compl_fin S)).apply_symm_apply ⟨i, by simpa using hi⟩)
        exact h1
      have htj : Sᶜ.orderEmbOfFin (card_compl_fin S) t = j := by
        have h1 := congrArg Subtype.val
          ((Sᶜ.orderIsoOfFin (card_compl_fin S)).apply_symm_apply ⟨j, by simpa using hj⟩)
        exact h1
      have hst : s < t := by
        have hlt : Sᶜ.orderEmbOfFin (card_compl_fin S) s < Sᶜ.orderEmbOfFin (card_compl_fin S) t := by
          rw [hsi, htj]; exact hij
        exact (Sᶜ.orderEmbOfFin (card_compl_fin S)).lt_iff_lt.mp hlt
      have hne := hv s t hst
      rw [← hsi, ← htj]
      rw [orderEmb_combineWord_not_mem, orderEmb_combineWord_not_mem]
      simpa [oddPermInv_inr] using hne

end Combine


section Weighted

/-- The weights of the odd construction: `b = x / (q - 3 + 3x)` on the three
exceptional labels and `a = 1 / (q - 3 + 3x)` on the ordinary labels. -/
noncomputable def oddWeight (q : ℕ) (x : ℝ) : OddColor q → ℝ
  | Sum.inl _ => x / ((q : ℝ) - 3 + 3 * x)
  | Sum.inr _ => 1 / ((q : ℝ) - 3 + 3 * x)

lemma oddWeight_inl (q : ℕ) (x : ℝ) (z : Fin 3) :
    oddWeight q x (Sum.inl z) = x / ((q : ℝ) - 3 + 3 * x) := rfl

lemma oddWeight_inr (q : ℕ) (x : ℝ) (z : Fin (q - 3)) :
    oddWeight q x (Sum.inr z) = 1 / ((q : ℝ) - 3 + 3 * x) := rfl

lemma oddWeight_oddPerm (q : ℕ) (x : ℝ) (z : OddColor q) :
    oddWeight q x (oddPerm q z) = oddWeight q x z := by
  rcases z with z | z <;> rfl

lemma oddWeight_oddPerm_iterate (q : ℕ) (x : ℝ) (n : ℕ) (z : OddColor q) :
    oddWeight q x ((oddPerm q)^[n] z) = oddWeight q x z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', oddWeight_oddPerm, ih]

/-- The weighted density of the odd palette equals the weighted sum over all
`oddPermInv`-avoiding words. -/
theorem weightedDensity_oddLabelPalette_eq_sum (k q : ℕ) (hq : 3 ≤ q) (x : ℝ) :
    weightedDensity (oddWeight q x) (oddLabelPalette k q hq)
      = ∑ y ∈ pAvoidWords (oddPermInv q) k, ∏ i : Fin k, oddWeight q x (y i) := by
  classical
  unfold weightedDensity
  refine Finset.sum_bij (fun c _ => oddToAvoid q c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [oddLabelPalette_allowed] at hc
    exact (mem_pAvoidWords _ _).mpr ((mem_labelAllowed_odd_iff hq c).mp hc)
  · intro c1 _ c2 _ h
    exact oddToAvoid_injective q h
  · intro y hy
    refine ⟨oddFromAvoid q y, ?_, ?_⟩
    · rw [oddLabelPalette_allowed, mem_labelAllowed_odd_iff hq]
      rw [oddToAvoid_oddFromAvoid]
      exact (mem_pAvoidWords _ _).mp hy
    · exact oddToAvoid_oddFromAvoid q y
  · intro c _
    unfold wordWeight
    apply Finset.prod_congr rfl
    intro i _
    have hci : c i = (oddPerm q)^[i.val] (oddToAvoid q c i) := by
      simp only [oddToAvoid]
      exact (oddPermInv_iterate_right q i.val (c i)).symm
    rw [hci, oddWeight_oddPerm_iterate]

end Weighted


section WeightedDecomp

variable {k q : ℕ}

/-- The weight of an assembled word factorises into the exceptional and
ordinary contributions. -/
lemma wordWeight_combineWord (S : Finset (Fin k)) (u : Fin S.card → Fin 3)
    (v : Fin (k - S.card) → Fin (q - 3)) (x : ℝ) :
    (∏ i : Fin k, oddWeight q x (combineWord S u v i))
      = (x / ((q : ℝ) - 3 + 3 * x)) ^ S.card *
        (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - S.card) := by
  classical
  set b : ℝ := x / ((q : ℝ) - 3 + 3 * x) with hb
  set a : ℝ := 1 / ((q : ℝ) - 3 + 3 * x) with ha
  have hterm : ∀ i : Fin k, oddWeight q x (combineWord S u v i) = if i ∈ S then b else a := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, combineWord_mem_left S u v hi]
      rfl
    · rw [if_neg hi, combineWord_not_mem S u v hi]
      rfl
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  rw [Finset.prod_ite (fun _ : Fin k => b) (fun _ => a)]
  have h1 : (Finset.univ.filter (fun i : Fin k => i ∈ S)) = S := by ext i; simp
  have h2 : (Finset.univ.filter (fun i : Fin k => ¬ i ∈ S)) = Sᶜ := by ext i; simp
  rw [h1, h2]
  simp only [Finset.prod_const, card_compl_fin]

/-- The assembling map `(u, v) ↦ combineWord S u v` is injective. -/
lemma combineWord_injective_pair (S : Finset (Fin k)) :
    Function.Injective (fun p : (Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3)) =>
      combineWord S p.1 p.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hu : u = u' := by
    funext t
    have hh := congrFun h (S.orderEmbOfFin rfl t)
    dsimp only at hh
    rw [orderEmb_combineWord_mem, orderEmb_combineWord_mem] at hh
    exact Sum.inl.inj hh
  have hv : v = v' := by
    funext t
    have hh := congrFun h (Sᶜ.orderEmbOfFin (card_compl_fin S) t)
    dsimp only at hh
    rw [orderEmb_combineWord_not_mem, orderEmb_combineWord_not_mem] at hh
    exact Sum.inr.inj hh
  rw [hu, hv]

/-- The weighted sum over avoiding words with exceptional support exactly `S`. -/
lemma sum_pAvoid_fixed_support (hq : 3 ≤ q) (S : Finset (Fin k)) (x : ℝ) :
    (∑ y ∈ (pAvoidWords (oddPermInv q) k).filter (fun y => supportE y = S),
        ∏ i : Fin k, oddWeight q x (y i))
      = ((pAvoidWords p3 S.card).card : ℝ) *
          ((pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) (k - S.card)).card : ℝ) *
          (x / ((q : ℝ) - 3 + 3 * x)) ^ S.card *
          (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - S.card) := by
  classical
  let U : Finset (Fin S.card → Fin 3) := pAvoidWords p3 S.card
  let V : Finset (Fin (k - S.card) → Fin (q - 3)) := pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) (k - S.card)
  let Pprod : Finset ((Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3))) :=
    U ×ˢ V
  let Wf : Finset (Fin k → OddColor q) :=
    (pAvoidWords (oddPermInv q) k).filter (fun y => supportE y = S)
  let φ : ((Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3))) →
      (Fin k → OddColor q) := fun p => combineWord S p.1 p.2
  have hφ : ∀ a ∈ Pprod, φ a ∈ Wf := by
    rintro ⟨u, v⟩ hav
    rw [Finset.mem_product] at hav
    obtain ⟨hu, hv⟩ := hav
    have huPA : PAvoid p3 u := (mem_pAvoidWords p3 u).mp hu
    have hvPA : PAvoid Fin.rev v := (mem_pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) v).mp hv
    rw [Finset.mem_filter]
    constructor
    · rw [mem_pAvoidWords]
      exact (pAvoid_combineWord_iff S u v).mpr ⟨huPA, hvPA⟩
    · exact supportE_combineWord S u v
  have hinj : Set.InjOn φ ↑Pprod := by
    intro a _ b _ hab
    exact combineWord_injective_pair S hab
  have hsurj : Set.SurjOn φ ↑Pprod ↑Wf := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨hyW, hyS⟩ := hy
    have hyPA : PAvoid (oddPermInv q) y := (mem_pAvoidWords _ y).mp hyW
    -- read off the exceptional letters at the positions of `S`
    have hu_exists : ∀ t : Fin S.card, ∃ z : Fin 3, y (S.orderEmbOfFin rfl t) = Sum.inl z := by
      intro t
      have hmemS : S.orderEmbOfFin rfl t ∈ S := Finset.orderEmbOfFin_mem S rfl t
      have hmemE : S.orderEmbOfFin rfl t ∈ supportE y := by
        rw [hyS]
        exact hmemS
      exact mem_supportE.mp hmemE
    let u : Fin S.card → Fin 3 := fun t => Classical.choose (hu_exists t)
    have hu_spec : ∀ t, y (S.orderEmbOfFin rfl t) = Sum.inl (u t) := fun t =>
      Classical.choose_spec (hu_exists t)
    have hv_exists : ∀ t : Fin (k - S.card),
        ∃ z : Fin (q - 3), y (Sᶜ.orderEmbOfFin (card_compl_fin S) t) = Sum.inr z := by
      intro t
      let x0 : Fin k := Sᶜ.orderEmbOfFin (card_compl_fin S) t
      have hxmem : x0 ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ (card_compl_fin S) t
      have hxnot : x0 ∉ S := Finset.mem_compl.mp hxmem
      cases hx : y x0 with
      | inl z =>
          exfalso
          have : x0 ∈ supportE y := mem_supportE.mpr ⟨z, hx⟩
          rw [hyS] at this
          exact hxnot this
      | inr z => exact ⟨z, rfl⟩
    let v : Fin (k - S.card) → Fin (q - 3) := fun t => Classical.choose (hv_exists t)
    have hv_spec : ∀ t, y (Sᶜ.orderEmbOfFin (card_compl_fin S) t) = Sum.inr (v t) := fun t =>
      Classical.choose_spec (hv_exists t)
    have hcomb : combineWord S u v = y := by
      funext pos
      by_cases hpos : pos ∈ S
      · let t : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨pos, hpos⟩
        have htpos : S.orderEmbOfFin rfl t = pos := by
          have h1 := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨pos, hpos⟩)
          exact h1
        rw [← htpos, orderEmb_combineWord_mem, hu_spec t]
      · let t : Fin (k - S.card) :=
          (Sᶜ.orderIsoOfFin (card_compl_fin S)).symm ⟨pos, by simpa using hpos⟩
        have htpos : Sᶜ.orderEmbOfFin (card_compl_fin S) t = pos := by
          have h1 := congrArg Subtype.val
            ((Sᶜ.orderIsoOfFin (card_compl_fin S)).apply_symm_apply
              ⟨pos, by simpa using hpos⟩)
          exact h1
        rw [← htpos, orderEmb_combineWord_not_mem, hv_spec t]
    have huPA : PAvoid p3 u := by
      have hpc : PAvoid (oddPermInv q) (combineWord S u v) := by rw [hcomb]; exact hyPA
      exact (pAvoid_combineWord_iff S u v).mp hpc |>.1
    have hvPA : PAvoid Fin.rev v := by
      have hpc : PAvoid (oddPermInv q) (combineWord S u v) := by rw [hcomb]; exact hyPA
      exact (pAvoid_combineWord_iff S u v).mp hpc |>.2
    refine ⟨(u, v), ?_, hcomb⟩
    show (u, v) ∈ Pprod
    rw [Finset.mem_product]
    exact ⟨(mem_pAvoidWords p3 u).mpr huPA, (mem_pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) v).mpr hvPA⟩
  have hsum : (∑ p ∈ Pprod, ∏ i : Fin k, oddWeight q x (φ p i))
      = ∑ y ∈ Wf, ∏ i : Fin k, oddWeight q x (y i) := by
    exact Finset.sum_nbij φ hφ hinj hsurj (fun _ _ => rfl)
  rw [← hsum]
  have hterm : ∀ p ∈ Pprod, (∏ i : Fin k, oddWeight q x (φ p i))
      = (x / ((q : ℝ) - 3 + 3 * x)) ^ S.card *
          (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - S.card) := by
    rintro ⟨u, v⟩ _
    exact wordWeight_combineWord S u v x
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_product]
  dsimp only [U, V]
  push_cast
  ring

end WeightedDecomp


section FinalCount

/-- For even `n`, `Fin.rev` has no fixed points. -/
lemma fin_rev_ne_self_of_even {n : ℕ} (hn : Even n) (x : Fin n) : Fin.rev x ≠ x := by
  rcases hn with ⟨m, hm⟩
  subst hm
  by_cases hm0 : m = 0
  · subst m
    exact Fin.elim0 x
  · intro hx
    have hval : (Fin.rev x).val = x.val := congrArg Fin.val hx
    simp [Fin.rev] at hval
    omega

/-- Summing a function of `S.card` over all subsets of `Fin k` reduces to a
sum over `j = 0,…,k` with binomial coefficients. -/
lemma sum_subsets_by_card (k : ℕ) (g : ℕ → ℝ) :
    (∑ S : Finset (Fin k), g S.card)
      = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * g j := by
  have hp : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by
    ext S
    simp
  have h := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin k))) g
  rw [hp] at h
  simpa [nsmul_eq_mul, Fintype.card_fin] using h

end FinalCount


section SumOverJ

variable {k q : ℕ}

/-- The weighted sum over all `oddPermInv`-avoiding words, written as a sum
over the number `j` of exceptional positions. -/
lemma weightedSum_pAvoid_odd_eq_sum_j (hq : 3 ≤ q) (heven : Even (q - 3))
    (hkq : 2 * k ≤ q - 3) (x : ℝ) :
    (∑ y ∈ pAvoidWords (oddPermInv q) k, ∏ i : Fin k, oddWeight q x (y i))
      = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3) *
            (x / ((q : ℝ) - 3 + 3 * x)) ^ j *
            (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - j) := by
  classical
  rw [← Finset.sum_fiberwise (pAvoidWords (oddPermInv q) k) (fun y => supportE y)
        (fun y => ∏ i : Fin k, oddWeight q x (y i))]
  trans (∑ S : Finset (Fin k),
      ((pAvoidWords p3 S.card).card : ℝ) *
        ((pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) (k - S.card)).card : ℝ) *
        (x / ((q : ℝ) - 3 + 3 * x)) ^ S.card *
        (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - S.card))
  · apply Finset.sum_congr rfl
    intro S _
    exact sum_pAvoid_fixed_support hq S x
  trans (∑ S : Finset (Fin k),
      exWeight S.card * Pj (k - S.card) ((q : ℝ) - 3) *
        (x / ((q : ℝ) - 3 + 3 * x)) ^ S.card *
        (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - S.card))
  · apply Finset.sum_congr rfl
    intro S _
    have h3card : ((pAvoidWords p3 S.card).card : ℝ) = exWeight S.card := by
      rw [card_pAvoidWords_p3]
      by_cases h : S.card = 0
      · simp [h, exWeight]
      · simp [h, exWeight]
    have hOcard : ((pAvoidWords (Fin.rev : Fin (q - 3) → Fin (q - 3)) (k - S.card)).card : ℝ)
        = Pj (k - S.card) ((q : ℝ) - 3) := by
      have hle : 2 * (k - S.card) ≤ Fintype.card (Fin (q - 3)) := by
        have hSle := Finset.card_le_univ S
        simp at hSle
        simp only [Fintype.card_fin]
        omega
      have hc := card_pAvoidWords_eq_Pj (γ := Fin (q - 3)) (p := Fin.rev)
        Fin.rev_involutive (fin_rev_ne_self_of_even heven) hle
      have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub hq
      simpa [hcast] using hc
    rw [h3card, hOcard]
  rw [sum_subsets_by_card k (fun j => exWeight j * Pj (k - j) ((q : ℝ) - 3) *
        (x / ((q : ℝ) - 3 + 3 * x)) ^ j *
        (1 / ((q : ℝ) - 3 + 3 * x)) ^ (k - j))]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SumOverJ


section MainOdd

/-- The weight vector of the odd construction is a probability law. -/
lemma oddWeight_nonneg {q : ℕ} {x : ℝ} (hq : 3 < q) (hx : 0 ≤ x) (z : OddColor q) :
    0 ≤ oddWeight q x z := by
  have hqR : (3 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 3 + 3 * x := by nlinarith
  rcases z with z | z
  · simp only [oddWeight_inl]
    positivity
  · simp only [oddWeight_inr]
    positivity

lemma oddWeight_sum {q : ℕ} {x : ℝ} (hq : 3 < q) (hx : 0 ≤ x) :
    ∑ z : OddColor q, oddWeight q x z = 1 := by
  have hqR : (3 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : (q : ℝ) - 3 + 3 * x ≠ 0 := by nlinarith
  rw [Fintype.sum_sum_type]
  simp only [oddWeight_inl, oddWeight_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub (le_of_lt hq)
  rw [hcast]
  field_simp [hden]
  ring

/-- **Odd construction, weighted density.**  For odd `q` and `x ≥ 0`, the
weighted density of the odd palette is `G_k(q, x) = W(x)/(q - 3 + 3x)^k`. -/
theorem weightedDensity_oddLabelPalette_eq_Gk {k q : ℕ} (hq : 3 < q) (heven : Even (q - 3))
    (hkq : 2 * k ≤ q - 3) (x : ℝ) (hx : 0 ≤ x) :
    weightedDensity (oddWeight q x) (oddLabelPalette k q (le_of_lt hq)) = Gk k q x := by
  have hq3 : 3 ≤ q := le_of_lt hq
  have hqR : (3 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : ((q : ℝ) - 3 + 3 * x) ≠ 0 := by nlinarith
  rw [weightedDensity_oddLabelPalette_eq_sum k q hq3 x]
  rw [weightedSum_pAvoid_odd_eq_sum_j hq3 heven hkq x]
  rw [Gk, Wk]
  conv_rhs => rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  field_simp [hden]
  simp only [div_eq_mul_inv, one_mul, mul_pow]
  have hpow : ((q : ℝ) - 3 + 3 * x)⁻¹ ^ j * ((q : ℝ) - 3 + 3 * x)⁻¹ ^ (k - j) *
      ((q : ℝ) - 3 + 3 * x) ^ k = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hjk, ← mul_pow]
    rw [inv_mul_cancel₀ hden]
    simp
  calc
    (Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3) *
        (x ^ j * ((q : ℝ) - 3 + 3 * x)⁻¹ ^ j) * ((q : ℝ) - 3 + 3 * x)⁻¹ ^ (k - j) *
        ((q : ℝ) - 3 + 3 * x) ^ k
      = ((Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3) * x ^ j) *
        (((q : ℝ) - 3 + 3 * x)⁻¹ ^ j * ((q : ℝ) - 3 + 3 * x)⁻¹ ^ (k - j) *
        ((q : ℝ) - 3 + 3 * x) ^ k) := by ring
    _ = (Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3) * x ^ j := by
        rw [hpow, mul_one]

end MainOdd


section OddLowerBound

/-- If `q` is odd and at least 3, then `q - 3` is even. -/
lemma even_sub_three_of_odd {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) : Even (q - 3) := by
  rcases hodd with ⟨m, hm⟩
  refine ⟨m - 1, ?_⟩
  omega

/-- The odd label-map palette is admissible whenever `F` is not `q`-colorable. -/
lemma oddLabelPalette_admissible {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Admissible (oddLabelPalette k q hq) (suspension F k) :=
  labelPalette_admissible hk (fun s z => oddEquiv q hq ((oddPerm q)^[s] z)) F hcolor

/-- **Odd construction, lower bound.**  For odd `q > 3`, any `x ≥ 0`, and any
`F` that is not `q`-colorable, the whole curve `G_k(q, x)` is a lower bound on
the uniform Turán density of the suspension. -/
theorem odd_lower_bound {k q : ℕ} (hk : 4 ≤ k) (hq : 3 < q) (heven : Even (q - 3))
    (hkq : 2 * k ≤ q - 3) (x : ℝ) (hx : 0 ≤ x)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Gk k q x ≤ uniformTuránDensity k (suspension F k) := by
  have hq3 : 3 ≤ q := le_of_lt hq
  have hadm := oddLabelPalette_admissible (q := q) hk hq3 F hcolor
  have hbound := thm_palette_weighted hk (suspension F k)
    (suspension_isKUniform F k (by omega)) (oddLabelPalette k q hq3) (oddWeight q x)
    (oddWeight_nonneg hq hx) (oddWeight_sum hq hx) hadm
  rwa [weightedDensity_oddLabelPalette_eq_Gk hq heven hkq x hx] at hbound

/-- The odd lower bound stated purely in terms of `Odd q` and `2k + 3 ≤ q`. -/
theorem odd_lower_bound_of_odd {k q : ℕ} (hk : 4 ≤ k) (hodd : Odd q) (hq : 2 * k + 3 ≤ q)
    (x : ℝ) (hx : 0 ≤ x)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Gk k q x ≤ uniformTuránDensity k (suspension F k) := by
  have hq3 : 3 < q := by omega
  exact odd_lower_bound hk hq3 (even_sub_three_of_odd hodd (by omega)) (by omega) x hx F hcolor

end OddLowerBound

end UniformTuran