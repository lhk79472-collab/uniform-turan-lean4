import MathPaper.UniformTuran.Counting
import Mathlib.Combinatorics.Enumerative.Stirling
import MathPaper.UniformTuran.Polynomials

/-!
# Recurrence for the number of p-avoiding words

We count p-avoiding words of length `k` by the number of distinct colours
they use.  Appending a letter either reuses one of the already used colours
(which are all allowed) or introduces a new colour, of which there are
`q - 2r` left.
-/

namespace UniformTuran

open Finset

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The number of distinct colours used by a word. -/
def usedColors {k : ℕ} (w : Fin k → γ) : ℕ :=
  (Finset.univ.image w).card

/-- `p`-avoiding words of length `k` using exactly `r` distinct colours. -/
noncomputable def pAvoidState (p : γ → γ) (k r : ℕ) : Finset (Fin k → γ) := by
  classical
  exact Finset.univ.filter (fun w => PAvoid p w ∧ usedColors w = r)

/-- The cardinality of `pAvoidState p k r`. -/
noncomputable def pAvoidCount (p : γ → γ) (k r : ℕ) : ℕ :=
  (pAvoidState p k r).card

@[simp] lemma mem_pAvoidState {p : γ → γ} {k r : ℕ} {w : Fin k → γ} :
    w ∈ pAvoidState p k r ↔ PAvoid p w ∧ usedColors w = r := by
  simp [pAvoidState]

lemma injective_of_involutive {p : γ → γ} (hp : Function.Involutive p) :
    Function.Injective p := by
  intro x y h
  calc x = p (p x) := (hp x).symm
    _ = p (p y) := by rw [h]
    _ = y := hp y

/-- A word is the `snoc` of its prefix and its last letter. -/
lemma snoc_prefix_last {k : ℕ} (w : Fin (k + 1) → γ) :
    Fin.snoc (fun i : Fin k => w i.castSucc) (w (Fin.last k)) = w := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- The colour set of `Fin.snoc u a` is `insert a (range u)`. -/
lemma image_snoc {k : ℕ} (u : Fin k → γ) (a : γ) :
    Finset.univ.image (Fin.snoc u a) = insert a (Finset.univ.image u) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  · intro hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨i, -, rfl⟩
    · exact Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, by simp [Fin.snoc_last]⟩
    · exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, by simp [Fin.snoc_castSucc]⟩

lemma usedColors_snoc {k : ℕ} (u : Fin k → γ) (a : γ) :
    usedColors (Fin.snoc u a) = (insert a (Finset.univ.image u)).card := by
  unfold usedColors
  rw [image_snoc]

/-- When `p` is an involution, appending `a` to `u` preserves the
`p`-avoiding property exactly when `u` is `p`-avoiding and `a` is not
`p(u_i)` for any `i`. -/
lemma PAvoid_snoc_iff {p : γ → γ} {k : ℕ} (u : Fin k → γ) (a : γ) :
    PAvoid p (Fin.snoc u a) ↔ PAvoid p u ∧ ∀ i : Fin k, a ≠ p (u i) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      have := h i.castSucc j.castSucc (by simpa using hij)
      simpa [Fin.snoc_castSucc] using this
    · intro i
      have := h i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using this
  · rintro ⟨h, ha⟩ i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · have hij' : i < j := by simpa using hij
        simpa [Fin.snoc_castSucc] using h i j hij'
      · simpa [Fin.snoc_castSucc, Fin.snoc_last] using ha i
    · exact absurd hij (not_lt_of_ge (Fin.le_last j))

/-- In a `p`-avoiding word, the used colours and their `p`-images are
disjoint. -/
lemma disjoint_image_p_image {p : γ → γ} (hp : Function.Involutive p)
    (hpf : ∀ x, p x ≠ x) {k : ℕ} {u : Fin k → γ} (hu : PAvoid p u) :
    Disjoint (Finset.univ.image u) ((Finset.univ.image u).image p) := by
  rw [Finset.disjoint_left]
  intro x hx hpx
  rw [Finset.mem_image] at hx hpx
  obtain ⟨i, -, hi⟩ := hx
  obtain ⟨y, hy, hpy⟩ := hpx
  rw [Finset.mem_image] at hy
  obtain ⟨j, -, hj⟩ := hy
  have hEq : p (u j) = u i := by rw [hj, hpy, hi]
  rcases lt_trichotomy i j with hij | hij | hij
  · have heq' : p (u i) = u j := by
      calc p (u i) = p (p (u j)) := by rw [hEq]
        _ = u j := hp (u j)
    exact hu i j hij heq'.symm
  · subst hij
    exact hpf (u i) hEq
  · exact hu j i hij hEq.symm


section Recurrence

lemma image_prefix_eq_image_snoc {k : ℕ} (w : Fin (k + 1) → γ) :
    Finset.univ.image w
      = insert (w (Fin.last k)) (Finset.univ.image (fun i : Fin k => w i.castSucc)) := by
  rw [← snoc_prefix_last w, image_snoc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- Number of p-avoiding words of length `k+1` using exactly `r` colours:
reuse one of the `r` used colours, or introduce a new colour. -/
theorem pAvoidCount_succ {p : γ → γ} (hp : Function.Involutive p)
    (hpf : ∀ x, p x ≠ x) (k r : ℕ) (hr : 1 ≤ r) :
    pAvoidCount p (k + 1) r
      = r * pAvoidCount p k r
        + (Fintype.card γ - 2 * (r - 1)) * pAvoidCount p k (r - 1) := by
  classical
  let S : Finset (Fin (k + 1) → γ) := pAvoidState p (k + 1) r
  let A : Finset (Fin k → γ) := pAvoidState p k r
  let B : Finset (Fin k → γ) := pAvoidState p k (r - 1)
  let pref : (Fin (k + 1) → γ) → Fin k → γ := fun w i => w i.castSucc
  let Sused : Finset (Fin (k + 1) → γ) :=
    S.filter (fun w => w (Fin.last k) ∈ Finset.univ.image (pref w))
  let Snew : Finset (Fin (k + 1) → γ) :=
    S.filter (fun w => w (Fin.last k) ∉ Finset.univ.image (pref w))
  have hsplit : S.card = Sused.card + Snew.card := by
    have hunion : S = Sused ∪ Snew := by
      ext w
      constructor
      · intro hw
        by_cases h : w (Fin.last k) ∈ Finset.univ.image (pref w)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hw, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw, h⟩))
      · intro hw
        rcases Finset.mem_union.mp hw with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
    have hdisj : Disjoint Sused Snew := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact hw2.2 hw1.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hSused : Sused.card = r * A.card := by
    have hT1 : (A.sigma (fun u : Fin k → γ => Finset.univ.image u)).card = r * A.card := by
      rw [Finset.card_sigma]
      calc (∑ u ∈ A, (Finset.univ.image u).card)
          = ∑ u ∈ A, r := by
            refine Finset.sum_congr rfl ?_
            intro u hu
            exact (mem_pAvoidState.mp hu).2
        _ = A.card * r := by simp [Finset.sum_const]
        _ = r * A.card := by rw [Nat.mul_comm]
    rw [← hT1]
    refine Finset.card_bij
      (fun w _ => (⟨pref w, w (Fin.last k)⟩ : Σ _ : Fin k → γ, γ)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sigma]
      rw [Finset.mem_filter] at hw
      obtain ⟨hwS, hwlast⟩ := hw
      obtain ⟨hwPA, hwused⟩ := mem_pAvoidState.mp hwS
      constructor
      · rw [mem_pAvoidState]
        constructor
        · intro i j hij
          have h := hwPA i.castSucc j.castSucc (by simpa using hij)
          simpa [pref] using h
        · change usedColors (pref w) = r
          show (Finset.univ.image (fun i : Fin k => w i.castSucc)).card = r
          rw [← hwused, usedColors, image_prefix_eq_image_snoc w, Finset.insert_eq_of_mem hwlast]
      · simpa [pref] using hwlast
    · intro w1 hw1 w2 hw2 heq
      have hpre : pref w1 = pref w2 := congrArg Sigma.fst heq
      have hlast : w1 (Fin.last k) = w2 (Fin.last k) := by
        simpa using congrArg Sigma.snd heq
      simp only [pref] at hpre
      rw [← snoc_prefix_last w1, ← snoc_prefix_last w2, hpre, hlast]
    · intro z hz
      rcases z with ⟨u, a⟩
      rw [Finset.mem_sigma] at hz
      obtain ⟨hzA, hzlast⟩ := hz
      obtain ⟨hzPA, hzused⟩ := mem_pAvoidState.mp hzA
      rw [Finset.mem_image] at hzlast
      obtain ⟨j, -, hj⟩ := hzlast
      have hmemU : a ∈ Finset.univ.image u := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have hdisj := disjoint_image_p_image hp hpf hzPA
      have hnew : ∀ i, a ≠ p (u i) := by
        intro i h
        have hmem : a ∈ (Finset.univ.image u).image p :=
          Finset.mem_image.mpr ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h.symm⟩
        exact (Finset.disjoint_left.mp hdisj hmemU) hmem
      let w : Fin (k + 1) → γ := Fin.snoc u a
      have hPAw : PAvoid p w := (PAvoid_snoc_iff u a).mpr ⟨hzPA, hnew⟩
      have husedw : usedColors w = r := by
        rw [usedColors_snoc, Finset.insert_eq_of_mem hmemU]
        exact hzused
      have hlastmem : w (Fin.last k) ∈ Finset.univ.image (pref w) := by
        simpa [w, pref, Fin.snoc_last, Fin.snoc_castSucc] using hmemU
      refine ⟨w, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨mem_pAvoidState.mpr ⟨hPAw, husedw⟩, hlastmem⟩
      · have h1 : pref w = u := by
          funext i
          simp [w, pref, Fin.snoc_castSucc]
        have h2 : w (Fin.last k) = a := by simp [w, Fin.snoc_last]
        have hwSigma : (⟨pref w, w (Fin.last k)⟩ : Σ _ : Fin k → γ, γ) = ⟨u, a⟩ := by
          rw [h1, h2]
        exact hwSigma
  have hSnew : Snew.card
      = (Fintype.card γ - 2 * (r - 1)) * B.card := by
    let T2 : Finset (Σ _ : Fin k → γ, γ) :=
      B.sigma (fun u : Fin k → γ =>
        Finset.univ \ ((Finset.univ.image u) ∪ ((Finset.univ.image u).image p)))
    have hT2 : T2.card = (Fintype.card γ - 2 * (r - 1)) * B.card := by
      rw [Finset.card_sigma]
      have hconst : ∀ u ∈ B,
          (Finset.univ \ ((Finset.univ.image u) ∪ ((Finset.univ.image u).image p))).card
            = Fintype.card γ - 2 * (r - 1) := by
        intro u hu
        obtain ⟨huPA, huused⟩ := mem_pAvoidState.mp hu
        have hdisj := disjoint_image_p_image hp hpf huPA
        have hsub : (Finset.univ.image u ∪ (Finset.univ.image u).image p) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hucard : (Finset.univ.image u).card = r - 1 := by
          simpa [usedColors] using huused
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (injective_of_involutive hp), hucard]
        simp only [Finset.card_univ]
        omega
      calc (∑ u ∈ B, (Finset.univ \ ((Finset.univ.image u) ∪ ((Finset.univ.image u).image p))).card)
          = ∑ u ∈ B, (Fintype.card γ - 2 * (r - 1)) := Finset.sum_congr rfl hconst
        _ = B.card * (Fintype.card γ - 2 * (r - 1)) := by simp [Finset.sum_const]
        _ = (Fintype.card γ - 2 * (r - 1)) * B.card := by rw [Nat.mul_comm]
    rw [← hT2]
    refine Finset.card_bij
      (fun w _ => (⟨pref w, w (Fin.last k)⟩ : Σ _ : Fin k → γ, γ)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sigma]
      rw [Finset.mem_filter] at hw
      obtain ⟨hwS, hwlast⟩ := hw
      obtain ⟨hwPA, hwused⟩ := mem_pAvoidState.mp hwS
      constructor
      · rw [mem_pAvoidState]
        constructor
        · intro i j hij
          have h := hwPA i.castSucc j.castSucc (by simpa using hij)
          simpa [pref] using h
        · have hcard : usedColors w = usedColors (pref w) + 1 := by
            unfold usedColors
            rw [image_prefix_eq_image_snoc w, Finset.card_insert_of_notMem hwlast]
          change usedColors (pref w) = r - 1
          omega
      · rw [Finset.mem_sdiff]
        constructor
        · exact Finset.mem_univ _
        · rw [Finset.mem_union, not_or]
          constructor
          · simpa [pref] using hwlast
          · intro hmem
            rw [Finset.mem_image] at hmem
            obtain ⟨y, hy, hpy⟩ := hmem
            rw [Finset.mem_image] at hy
            obtain ⟨i, -, hi⟩ := hy
            have hcontr := hwPA i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)
            have hyy : p (pref w i) = w (Fin.last k) := by
              dsimp only at hi
              rw [hi]
              exact hpy
            exact hcontr hyy.symm
    · intro w1 hw1 w2 hw2 heq
      have hpre : pref w1 = pref w2 := congrArg Sigma.fst heq
      have hlast : w1 (Fin.last k) = w2 (Fin.last k) := by
        simpa using congrArg Sigma.snd heq
      simp only [pref] at hpre
      rw [← snoc_prefix_last w1, ← snoc_prefix_last w2, hpre, hlast]
    · intro z hz
      rcases z with ⟨u, a⟩
      rw [Finset.mem_sigma] at hz
      obtain ⟨huB, ha⟩ := hz
      obtain ⟨huPA, huused⟩ := mem_pAvoidState.mp huB
      rw [Finset.mem_sdiff] at ha
      obtain ⟨-, ha⟩ := ha
      rw [Finset.mem_union, not_or] at ha
      obtain ⟨haNotU, haNotP⟩ := ha
      have hnew : ∀ i, a ≠ p (u i) := by
        intro i h
        exact haNotP (Finset.mem_image.mpr ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h.symm⟩)
      let w : Fin (k + 1) → γ := Fin.snoc u a
      have hPAw : PAvoid p w := (PAvoid_snoc_iff u a).mpr ⟨huPA, hnew⟩
      have husedw : usedColors w = r := by
        have hucard : (Finset.univ.image u).card = r - 1 := by
          simpa [usedColors] using huused
        rw [usedColors_snoc, Finset.card_insert_of_notMem haNotU, hucard]
        omega
      have hlastnot : w (Fin.last k) ∉ Finset.univ.image (pref w) := by
        simpa [w, pref, Fin.snoc_last, Fin.snoc_castSucc] using haNotU
      refine ⟨w, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨mem_pAvoidState.mpr ⟨hPAw, husedw⟩, hlastnot⟩
      · have h1 : pref w = u := by
          funext i
          simp [w, pref, Fin.snoc_castSucc]
        have h2 : w (Fin.last k) = a := by simp [w, Fin.snoc_last]
        have hwSigma : (⟨pref w, w (Fin.last k)⟩ : Σ _ : Fin k → γ, γ) = ⟨u, a⟩ := by
          rw [h1, h2]
        exact hwSigma
  calc pAvoidCount p (k + 1) r = S.card := rfl
    _ = Sused.card + Snew.card := hsplit
    _ = r * A.card + (Fintype.card γ - 2 * (r - 1)) * B.card := by rw [hSused, hSnew]
    _ = r * pAvoidCount p k r
          + (Fintype.card γ - 2 * (r - 1)) * pAvoidCount p k (r - 1) := rfl

end Recurrence

/-- Closed formula for the number of p-avoiding words with exactly `r`
colours: `S(k,r) * ∏_{i<r} (q - 2i)`. -/
theorem pAvoidCount_eq_formula {p : γ → γ} (hp : Function.Involutive p)
    (hpf : ∀ x, p x ≠ x) (k r : ℕ) :
    pAvoidCount p k r
      = Nat.stirlingSecond k r *
          ∏ i ∈ Finset.range r, (Fintype.card γ - 2 * i) := by
  induction k generalizing r with
  | zero =>
      rcases r with r | r
      · simp [pAvoidCount, pAvoidState, usedColors, PAvoid]
      · simp [pAvoidCount, pAvoidState, usedColors]
  | succ k ih =>
      rcases r with r | r
      · -- no word of positive length uses zero colours
        have hzero : pAvoidCount p (k + 1) 0 = 0 := by
          rw [pAvoidCount, pAvoidState]
          rw [Finset.card_eq_zero]
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hw
          have hpos : 0 < usedColors w := by
            unfold usedColors
            exact Finset.card_pos.mpr ⟨w 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
          omega
        rw [hzero]
        simp [Nat.stirlingSecond_succ_zero]
      · have hr : 1 ≤ r + 1 := by omega
        rw [pAvoidCount_succ hp hpf k (r + 1) hr]
        rw [ih (r + 1)]
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub, ih r]
        have hS : Nat.stirlingSecond (k + 1) (r + 1)
            = (r + 1) * Nat.stirlingSecond k (r + 1) + Nat.stirlingSecond k r :=
          Nat.stirlingSecond_succ_succ k r
        rw [hS]
        rw [Finset.prod_range_succ]
        ring


/-- `pAvoidWords` decomposes by the number of distinct colours used. -/
theorem pAvoidWords_card_eq_sum {p : γ → γ} (hp : Function.Involutive p)
    (hpf : ∀ x, p x ≠ x) (k : ℕ) :
    (pAvoidWords p k).card = ∑ r ∈ Finset.range (k + 1), pAvoidCount p k r := by
  classical
  have hpartition : pAvoidWords p k
      = (Finset.range (k + 1)).biUnion (fun r => pAvoidState p k r) := by
    ext w
    simp only [pAvoidWords, pAvoidState, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hw
      refine ⟨usedColors w, ?_, hw, rfl⟩
      unfold usedColors
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := w)
      simpa using this
    · rintro ⟨r, -, hw, rfl⟩
      exact hw
  rw [hpartition, Finset.card_biUnion]
  · rfl
  · intro a _ b _ hab
    change Disjoint (pAvoidState p k a) (pAvoidState p k b)
    rw [Finset.disjoint_left]
    intro w hwa hwb
    exact hab ((mem_pAvoidState.mp hwa).2.symm.trans (mem_pAvoidState.mp hwb).2)

/-- Cardinality in real number form: the number of `p`-avoiding words of
length `k` is `P_k(q)` where `q = |γ|` (assuming `q ≥ 2k`). -/
theorem card_pAvoidWords_eq_Pj {p : γ → γ} (hp : Function.Involutive p)
    (hpf : ∀ x, p x ≠ x) {k : ℕ} (hq : 2 * k ≤ Fintype.card γ) :
    ((pAvoidWords p k).card : ℝ) = Pj k (Fintype.card γ) := by
  rw [pAvoidWords_card_eq_sum hp hpf k]
  rw [Nat.cast_sum]
  unfold Pj
  apply Finset.sum_congr rfl
  intro r hr
  rw [pAvoidCount_eq_formula hp hpf k r]
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hik : i < k := by
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hr
    omega
  have hle : 2 * i ≤ Fintype.card γ := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- For an involution `p` on `Fin q` without fixed points, the label-map
palette has exactly `P_k(q)` allowed words (when `q ≥ 2k`). -/
theorem card_labelAllowed_eq_Pj {q : ℕ} {p : Fin q → Fin q}
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x) {k : ℕ} (hq : 2 * k ≤ q) :
    ((labelAllowed k q (fun s => p^[s])).card : ℝ) = Pj k q := by
  rw [card_labelAllowed_eq_pAvoidWords (k := k) (q := q) (p := p) hp]
  have h := card_pAvoidWords_eq_Pj (γ := Fin q) hp hpf (k := k) (by simpa using hq)
  simpa using h

/-- The density of the even label-map palette is `B_k(q)`. -/
theorem density_labelAllowed_eq_Bk {q : ℕ} {p : Fin q → Fin q}
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x) {k : ℕ} (hk : 2 * k ≤ q)
    (hqpos : 0 < q) :
    (labelPalette k q (fun s => p^[s])).density = Bk k q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hqpos
  unfold Palette.density labelPalette
  rw [card_labelAllowed_eq_Pj hp hpf hk]
  simp only [Fintype.card_fin]
  calc Pj k (q : ℝ) / (q : ℝ) ^ k = (q : ℝ)⁻¹ ^ k * Pj k (q : ℝ) := by
        rw [div_eq_mul_inv, inv_pow]
        ring
    _ = Bk k q := by
        unfold Bk bk
        rw [inv_inv]
end UniformTuran
