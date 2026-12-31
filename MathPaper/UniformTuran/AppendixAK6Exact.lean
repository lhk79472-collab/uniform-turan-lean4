import MathPaper.UniformTuran.SmallK6

/-!
# Exact Appendix A.3 counts, estimates, and penalty for `k = 6`

Formalizes the exact statements of Appendix A.3 (`sec:k6`) of the paper:
- `lem_six_counts` (`lem:six-counts`):
  * `(nkr 6 0, ..., nkr 6 5) = (1, 15, 105, 480, 1545, 3031)` (`eq:six-bip-counts`),
  * odd-edge cyclic bipartite counts `405` (rank 4) and `490` (rank 5),
  * even-edge non-bipartite rank totals `(0, 0, 0, 255, 1546, 12047)`,
  * exact triangle-free even-edge non-bipartite count `360` (all rank 5).
- `Jk_6_exact` and `lem_k6_estimates` (`lem:k6-estimates`):
  * `eq:k6-closure` and `eq:k6-functional` (with exact `Jk 6 M = 7 + 192 M + 2678 M^2 + (60620/3) M^3`).
- `Lambda6`, `Lambda6_150000_lt`, and `k6_penalty_exact`:
  * `Lambda6 h = 55454 h + 136857600 h^2 + 171799056196 h^3 + 116666827200000 h^4`,
  * `Lambda6 (1 / 150000) < 2 / 5`,
  * `eventProb μ (GoodWord R) ≤ Bk 6 q - (3 / 5) * totalDelta μ R h` for `q ≥ 150000` and `h ≤ M ≤ 90 h`.

All exact counts over the `2^15 = 32768` subgraphs of `K_6` are proved by pure-kernel
`decide` on 16 packed 2048-mask chunks (zero `native_decide`, zero `sorry`, zero new axioms).
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable
attribute [local irreducible] fourCycles allEdges

namespace K6Exact

/-! ### Section 1: 15-bit representation of subgraphs of `K_6` -/

/-- Canonical enumeration of the 15 edges of `K_6`. -/
def edgePair : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 1) | ⟨1, _⟩  => (0, 2) | ⟨2, _⟩  => (0, 3) | ⟨3, _⟩  => (0, 4) | ⟨4, _⟩  => (0, 5)
  | ⟨5, _⟩  => (1, 2) | ⟨6, _⟩  => (1, 3) | ⟨7, _⟩  => (1, 4) | ⟨8, _⟩  => (1, 5)
  | ⟨9, _⟩  => (2, 3) | ⟨10, _⟩ => (2, 4) | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (3, 5) | ⟨14, _⟩ => (4, 5)

def edgeAt (i : Fin 15) : Sym2 (Fin 6) := s((edgePair i).1, (edgePair i).2)

private lemma edgePair_lt (i : Fin 15) : (edgePair i).1 < (edgePair i).2 := by
  fin_cases i <;> decide

private lemma edgeAt_injective : Function.Injective edgeAt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [edgeAt, edgePair, Sym2.eq_iff] at h ⊢

private lemma edgeAt_mem_allEdges (i : Fin 15) : edgeAt i ∈ allEdges 6 := by
  rw [mem_allEdges, edgeAt, Sym2.mk_isDiag_iff]
  exact ne_of_lt (edgePair_lt i)

private lemma mem_allEdges_iff_exists_edgeAt (e : Sym2 (Fin 6)) :
    e ∈ allEdges 6 ↔ ∃ i : Fin 15, edgeAt i = e := by
  constructor
  · intro he
    rw [mem_allEdges] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      fin_cases u <;> fin_cases v <;> first
        | exact absurd rfl huv
        | exact ⟨0, by decide⟩  | exact ⟨1, by decide⟩  | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩  | exact ⟨4, by decide⟩  | exact ⟨5, by decide⟩
        | exact ⟨6, by decide⟩  | exact ⟨7, by decide⟩  | exact ⟨8, by decide⟩
        | exact ⟨9, by decide⟩  | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩
        | exact ⟨12, by decide⟩ | exact ⟨13, by decide⟩ | exact ⟨14, by decide⟩
  · rintro ⟨i, rfl⟩; exact edgeAt_mem_allEdges i

/-- Edge subset encoded by the low 15 bits of `m`. -/
def maskToEdges (m : ℕ) : Finset (Sym2 (Fin 6)) :=
  (Finset.univ.filter (fun i : Fin 15 => m.testBit i.val = true)).image edgeAt

private lemma maskToEdges_subset (m : ℕ) : maskToEdges m ⊆ allEdges 6 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact edgeAt_mem_allEdges i

private lemma edgeAt_mem_maskToEdges_iff (m : ℕ) (i : Fin 15) :
    edgeAt i ∈ maskToEdges m ↔ m.testBit i.val = true := by
  simp only [maskToEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, heq⟩; rwa [edgeAt_injective heq] at hj
  · intro hi; exact ⟨i, hi, rfl⟩

/-- Popcount of the low 15 bits of `m`. -/
def pop15 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) +
  ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1) +
  ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1) + ((m >>> 12) &&& 1) + ((m >>> 13) &&& 1) + ((m >>> 14) &&& 1)

private lemma shift_and_one_eq_testBit (m k : ℕ) :
    ((m >>> k) &&& 1) = (m.testBit k).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ k % 2 = 1
  · simp [h]
  · have h0 : m / 2 ^ k % 2 = 0 := by omega
    simp [h0]

private lemma maskToEdges_card (m : ℕ) : (maskToEdges m).card = pop15 m := by
  unfold maskToEdges
  rw [Finset.card_image_of_injective _ edgeAt_injective]
  have hcard : (Finset.univ.filter (fun i : Fin 15 => m.testBit i.val = true)).card =
      ∑ i : Fin 15, (m.testBit i.val).toNat := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by cases m.testBit i.val <;> simp)
  rw [hcard]
  have hfin15 : ∑ i : Fin 15, (m.testBit i.val).toNat =
      (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat +
      (m.testBit 3).toNat + (m.testBit 4).toNat + (m.testBit 5).toNat +
      (m.testBit 6).toNat + (m.testBit 7).toNat + (m.testBit 8).toNat +
      (m.testBit 9).toNat + (m.testBit 10).toNat + (m.testBit 11).toNat +
      (m.testBit 12).toNat + (m.testBit 13).toNat + (m.testBit 14).toNat := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (m.testBit k).toNat)]
    simp [Finset.sum_range_succ]
  rw [hfin15]
  unfold pop15
  have h0 : (m &&& 1) = (m.testBit 0).toNat := by simpa using shift_and_one_eq_testBit m 0
  rw [h0]
  simp only [shift_and_one_eq_testBit]

private lemma maskToEdges_injOn :
    Set.InjOn maskToEdges ((Finset.range 32768 : Finset ℕ) : Set ℕ) := by
  intro m1 hm1 m2 hm2 hEq
  have hlt1 : m1 < 2 ^ 15 := by simpa using Finset.mem_range.mp hm1
  have hlt2 : m2 < 2 ^ 15 := by simpa using Finset.mem_range.mp hm2
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · have hiff := congrArg (fun S => edgeAt ⟨k, hk⟩ ∈ S) hEq
    simp only [edgeAt_mem_maskToEdges_iff] at hiff
    exact Bool.eq_iff_iff.mpr (Iff.of_eq hiff)
  · have hk1 : m1.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hk2 : m2.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hk1, hk2]

private lemma maskToEdges_surj (T : Finset (Sym2 (Fin 6))) (hT : T ⊆ allEdges 6) :
    ∃ m ∈ Finset.range 32768, maskToEdges m = T := by
  let b (i : Fin 15) : Bool := decide (edgeAt i ∈ T)
  let m : ℕ :=
    (b 0).toNat + 2 * ((b 1).toNat + 2 * ((b 2).toNat + 2 * ((b 3).toNat + 2 * ((b 4).toNat +
    2 * ((b 5).toNat + 2 * ((b 6).toNat + 2 * ((b 7).toNat + 2 * ((b 8).toNat + 2 * ((b 9).toNat +
    2 * ((b 10).toNat + 2 * ((b 11).toNat + 2 * ((b 12).toNat + 2 * ((b 13).toNat + 2 * (b 14).toNat)))))))))))))
  have hble : ∀ i : Fin 15, (b i).toNat ≤ 1 := fun i => by cases b i <;> decide
  have hmlt : m < 32768 := by
    have := hble 0; have := hble 1; have := hble 2; have := hble 3; have := hble 4
    have := hble 5; have := hble 6; have := hble 7; have := hble 8; have := hble 9
    have := hble 10; have := hble 11; have := hble 12; have := hble 13; have := hble 14
    dsimp [m]; omega
  have hbit0 : ∀ (x : Bool) (n : ℕ), (x.toNat + 2 * n).testBit 0 = x := by
    intro x n; cases x <;> simp [Nat.testBit_zero]
  have hbitS : ∀ (x : Bool) (n k : ℕ), (x.toNat + 2 * n).testBit (k + 1) = n.testBit k := by
    intro x n k; cases x <;> simp [Nat.testBit_succ, Nat.add_mul_div_left]
  have htb : ∀ i : Fin 15, m.testBit i.val = b i := fun i => by
    dsimp [m]
    fin_cases i <;> simp [hbit0, hbitS, Nat.testBit_zero]
    cases (b 14) <;> decide
  refine ⟨m, Finset.mem_range.mpr hmlt, ?_⟩
  ext e; constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have := (Finset.mem_filter.mp hi).2
    rw [htb i] at this; simpa [b] using this
  · intro he
    obtain ⟨i, rfl⟩ := (mem_allEdges_iff_exists_edgeAt e).mp (hT he)
    exact (edgeAt_mem_maskToEdges_iff m i).mpr (by rw [htb i]; simp [b, he])

private lemma card_powerset_filter_eq_mask {P : Finset (Sym2 (Fin 6)) → Prop}
    {Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ m ∈ Finset.range 32768, P (maskToEdges m) ↔ Q m) :
    ((allEdges 6).powerset.filter P).card = ((Finset.range 32768).filter Q).card := by
  symm
  refine Finset.card_bij (fun m _ => maskToEdges m) ?_ ?_ ?_
  · intro m hm
    have ⟨hmr, hQ⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (maskToEdges_subset m), (hPQ m hmr).mpr hQ⟩
  · intro m1 h1 m2 h2 hEq
    exact maskToEdges_injOn (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hEq
  · intro T hT
    have ⟨hTp, hP⟩ := Finset.mem_filter.mp hT
    obtain ⟨m, hmr, rfl⟩ := maskToEdges_surj T (Finset.mem_powerset.mp hTp)
    exact ⟨m, Finset.mem_filter.mpr ⟨hmr, (hPQ m hmr).mp hP⟩, rfl⟩

private lemma adj_maskToEdges_iff (m : ℕ) (u v : Fin 6) :
    (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).Adj u v ↔
    ∃ i : Fin 15, m.testBit i.val = true ∧ edgeAt i = s(u, v) := by
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · rintro ⟨hm, _⟩
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩
  · rintro ⟨i, hi, heq⟩
    refine ⟨by rw [← heq]; exact (edgeAt_mem_maskToEdges_iff m i).mpr hi, ?_⟩
    intro hEq; subst hEq
    have := edgeAt_mem_allEdges i; rw [heq, mem_allEdges] at this
    exact this (by simp [Sym2.IsDiag])

/-! ### Section 2: Computable triangle, bipartiteness, and rank classifiers -/

def hasTri6 (m : ℕ) : Bool :=
  (m &&& 35 == 35) || (m &&& 69 == 69) || (m &&& 137 == 137) || (m &&& 273 == 273) ||
  (m &&& 518 == 518) || (m &&& 1034 == 1034) || (m &&& 2066 == 2066) ||
  (m &&& 4108 == 4108) || (m &&& 8212 == 8212) || (m &&& 16408 == 16408) ||
  (m &&& 608 == 608) || (m &&& 1184 == 1184) || (m &&& 2336 == 2336) ||
  (m &&& 4288 == 4288) || (m &&& 8512 == 8512) || (m &&& 16768 == 16768) ||
  (m &&& 5632 == 5632) || (m &&& 10752 == 10752) || (m &&& 19456 == 19456) ||
  (m &&& 28672 == 28672)

private lemma and_eq_right_iff_testBit (m t : ℕ) :
    (m &&& t) = t ↔ ∀ k, t.testBit k = true → m.testBit k = true := by
  rw [Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_and]
  constructor
  · intro h k hk; have := h k; simp [hk] at this; exact this
  · intro h k; cases ht : t.testBit k
    · simp
    · simp [h k ht]

private lemma and_eq_left_iff_testBit (m b : ℕ) :
    (m &&& b) = m ↔ ∀ k, m.testBit k = true → b.testBit k = true := by
  rw [Nat.and_comm]; exact and_eq_right_iff_testBit b m

private lemma hasTri6_triple_iff (m : ℕ) (a b c : Fin 6) (iab iac ibc : Fin 15) (tm : ℕ)
    (htb : ∀ k, tm.testBit k = true ↔ k = iab.val ∨ k = iac.val ∨ k = ibc.val)
    (heab : edgeAt iab = s(a, b)) (heac : edgeAt iac = s(a, c)) (hebc : edgeAt ibc = s(b, c))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((m &&& tm) == tm) = true ↔
      cliqueOn ({a, b, c} : Finset (Fin 6)) ≤
        SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6))) := by
  rw [beq_iff_eq, and_eq_right_iff_testBit]
  have h1 : ∀ u v : Fin 6,
      (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).Adj u v ↔
      s(u, v) ∈ maskToEdges m ∧ u ≠ v := fun u v => by
    rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · intro hm u v huv
    rw [cliqueOn_adj] at huv
    rcases huv with ⟨huvne, hu, hv⟩
    rw [h1]; refine ⟨?_, huvne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huvne
    · rw [← heab, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inl rfl))
    · rw [← heac, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inr (Or.inl rfl)))
    · rw [Sym2.eq_swap, ← heab, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inl rfl))
    · exact absurd rfl huvne
    · rw [← hebc, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inr (Or.inr rfl)))
    · rw [Sym2.eq_swap, ← heac, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inr (Or.inl rfl)))
    · rw [Sym2.eq_swap, ← hebc, edgeAt_mem_maskToEdges_iff]; exact hm _ ((htb _).mpr (Or.inr (Or.inr rfl)))
    · exact absurd rfl huvne
  · intro hle k hk
    rcases (htb k).mp hk with rfl | rfl | rfl
    · have := ((h1 a b).mp (hle (cliqueOn_adj.mpr ⟨hab, by simp, by simp⟩))).1
      rwa [← heab, edgeAt_mem_maskToEdges_iff] at this
    · have := ((h1 a c).mp (hle (cliqueOn_adj.mpr ⟨hac, by simp, by simp⟩))).1
      rwa [← heac, edgeAt_mem_maskToEdges_iff] at this
    · have := ((h1 b c).mp (hle (cliqueOn_adj.mpr ⟨hbc, by simp, by simp⟩))).1
      rwa [← hebc, edgeAt_mem_maskToEdges_iff] at this

private lemma finset_card3_cases (S : Finset (Fin 6)) (hS : S.card = 3) :
    S = {0,1,2} ∨ S = {0,1,3} ∨ S = {0,1,4} ∨ S = {0,1,5} ∨
    S = {0,2,3} ∨ S = {0,2,4} ∨ S = {0,2,5} ∨
    S = {0,3,4} ∨ S = {0,3,5} ∨ S = {0,4,5} ∨
    S = {1,2,3} ∨ S = {1,2,4} ∨ S = {1,2,5} ∨
    S = {1,3,4} ∨ S = {1,3,5} ∨ S = {1,4,5} ∨
    S = {2,3,4} ∨ S = {2,3,5} ∨ S = {2,4,5} ∨ S = {3,4,5} := by
  have h : ∀ T : Finset (Fin 6), T.card = 3 →
      T = {0,1,2} ∨ T = {0,1,3} ∨ T = {0,1,4} ∨ T = {0,1,5} ∨
      T = {0,2,3} ∨ T = {0,2,4} ∨ T = {0,2,5} ∨
      T = {0,3,4} ∨ T = {0,3,5} ∨ T = {0,4,5} ∨
      T = {1,2,3} ∨ T = {1,2,4} ∨ T = {1,2,5} ∨
      T = {1,3,4} ∨ T = {1,3,5} ∨ T = {1,4,5} ∨
      T = {2,3,4} ∨ T = {2,3,5} ∨ T = {2,4,5} ∨ T = {3,4,5} := by decide
  exact h S hS

private lemma hasTri6_iff (m : ℕ) :
    hasTri6 m = true ↔ ContainsTriangle (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))) := by
  have ht : ∀ (a b c : ℕ) (tm : ℕ), a < 15 → b < 15 → c < 15 →
      ((∀ k, k < 15 → (tm.testBit k = true ↔ k = a ∨ k = b ∨ k = c)) ∧ tm < 32768) →
      (∀ k, tm.testBit k = true ↔ k = a ∨ k = b ∨ k = c) := fun a b c tm ha hb hc ⟨h, hlt⟩ k => by
    by_cases hk : k < 15
    · exact h k hk
    · have hf : tm.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hlt : tm < 2 ^ 15) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hf]; exact ⟨by omega, by omega, by omega⟩
  have b0  := hasTri6_triple_iff m 0 1 2 0 1 5 35    (ht 0 1 5 35 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b1  := hasTri6_triple_iff m 0 1 3 0 2 6 69    (ht 0 2 6 69 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2  := hasTri6_triple_iff m 0 1 4 0 3 7 137   (ht 0 3 7 137 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b3  := hasTri6_triple_iff m 0 1 5 0 4 8 273   (ht 0 4 8 273 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b4  := hasTri6_triple_iff m 0 2 3 1 2 9 518   (ht 1 2 9 518 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b5  := hasTri6_triple_iff m 0 2 4 1 3 10 1034 (ht 1 3 10 1034 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b6  := hasTri6_triple_iff m 0 2 5 1 4 11 2066 (ht 1 4 11 2066 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b7  := hasTri6_triple_iff m 0 3 4 2 3 12 4108 (ht 2 3 12 4108 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b8  := hasTri6_triple_iff m 0 3 5 2 4 13 8212 (ht 2 4 13 8212 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b9  := hasTri6_triple_iff m 0 4 5 3 4 14 16408 (ht 3 4 14 16408 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b10 := hasTri6_triple_iff m 1 2 3 5 6 9 608   (ht 5 6 9 608 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b11 := hasTri6_triple_iff m 1 2 4 5 7 10 1184 (ht 5 7 10 1184 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b12 := hasTri6_triple_iff m 1 2 5 5 8 11 2336 (ht 5 8 11 2336 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b13 := hasTri6_triple_iff m 1 3 4 6 7 12 4288 (ht 6 7 12 4288 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b14 := hasTri6_triple_iff m 1 3 5 6 8 13 8512 (ht 6 8 13 8512 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b15 := hasTri6_triple_iff m 1 4 5 7 8 14 16768 (ht 7 8 14 16768 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b16 := hasTri6_triple_iff m 2 3 4 9 10 12 5632 (ht 9 10 12 5632 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b17 := hasTri6_triple_iff m 2 3 5 9 11 13 10752 (ht 9 11 13 10752 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b18 := hasTri6_triple_iff m 2 4 5 10 11 14 19456 (ht 10 11 14 19456 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b19 := hasTri6_triple_iff m 3 4 5 12 13 14 28672 (ht 12 13 14 28672 (by omega) (by omega) (by omega) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold hasTri6 ContainsTriangle
  simp only [Bool.or_eq_true, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
    b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
  constructor
  · rintro (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨{0,1,2}, by decide, h⟩
    · exact ⟨{0,1,3}, by decide, h⟩
    · exact ⟨{0,1,4}, by decide, h⟩
    · exact ⟨{0,1,5}, by decide, h⟩
    · exact ⟨{0,2,3}, by decide, h⟩
    · exact ⟨{0,2,4}, by decide, h⟩
    · exact ⟨{0,2,5}, by decide, h⟩
    · exact ⟨{0,3,4}, by decide, h⟩
    · exact ⟨{0,3,5}, by decide, h⟩
    · exact ⟨{0,4,5}, by decide, h⟩
    · exact ⟨{1,2,3}, by decide, h⟩
    · exact ⟨{1,2,4}, by decide, h⟩
    · exact ⟨{1,2,5}, by decide, h⟩
    · exact ⟨{1,3,4}, by decide, h⟩
    · exact ⟨{1,3,5}, by decide, h⟩
    · exact ⟨{1,4,5}, by decide, h⟩
    · exact ⟨{2,3,4}, by decide, h⟩
    · exact ⟨{2,3,5}, by decide, h⟩
    · exact ⟨{2,4,5}, by decide, h⟩
    · exact ⟨{3,4,5}, by decide, h⟩
  · rintro ⟨S, hSc, hle⟩
    rcases finset_card3_cases S hSc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hle]

def bipMask (c : ℕ) : ℕ :=
  let b (i : ℕ) := (c >>> i) &&& 1
  (if b 0 != b 1 then 1 else 0) + (if b 0 != b 2 then 2 else 0) + (if b 0 != b 3 then 4 else 0) +
  (if b 0 != b 4 then 8 else 0) + (if b 0 != b 5 then 16 else 0) + (if b 1 != b 2 then 32 else 0) +
  (if b 1 != b 3 then 64 else 0) + (if b 1 != b 4 then 128 else 0) + (if b 1 != b 5 then 256 else 0) +
  (if b 2 != b 3 then 512 else 0) + (if b 2 != b 4 then 1024 else 0) + (if b 2 != b 5 then 2048 else 0) +
  (if b 3 != b 4 then 4096 else 0) + (if b 3 != b 5 then 8192 else 0) + (if b 4 != b 5 then 16384 else 0)

def bipMaskList : List ℕ :=
  [0, 31, 481, 510, 3618, 3645, 4035, 4060, 12868, 12891, 13221, 13242, 15462, 15481, 15751, 15768,
   21640, 21655, 21865, 21878, 23210, 23221, 23371, 23380, 26316, 26323, 26413, 26418, 26862, 26865,
   26895, 26896]

def isBip6 (m : ℕ) : Bool :=
  (m == 0) ||
  (m &&& 31 == m) || (m &&& 481 == m) || (m &&& 510 == m) || (m &&& 3618 == m) ||
  (m &&& 3645 == m) || (m &&& 4035 == m) || (m &&& 4060 == m) || (m &&& 12868 == m) ||
  (m &&& 12891 == m) || (m &&& 13221 == m) || (m &&& 13242 == m) || (m &&& 15462 == m) ||
  (m &&& 15481 == m) || (m &&& 15751 == m) || (m &&& 15768 == m) || (m &&& 21640 == m) ||
  (m &&& 21655 == m) || (m &&& 21865 == m) || (m &&& 21878 == m) || (m &&& 23210 == m) ||
  (m &&& 23221 == m) || (m &&& 23371 == m) || (m &&& 23380 == m) || (m &&& 26316 == m) ||
  (m &&& 26323 == m) || (m &&& 26413 == m) || (m &&& 26418 == m) || (m &&& 26862 == m) ||
  (m &&& 26865 == m) || (m &&& 26895 == m) || (m &&& 26896 == m)

private lemma bipMaskList_eq : (List.range 32).map bipMask = bipMaskList := by decide

private lemma isBip6_iff_exists_bipMask (m : ℕ) :
    isBip6 m = true ↔ ∃ c < 32, (m &&& bipMask c) = m := by
  have h1 : isBip6 m = true ↔ ∃ bm ∈ bipMaskList, (m &&& bm) = m := by
    unfold isBip6 bipMaskList
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact ⟨0, by simp, by simp [h.symm]⟩
      · exact ⟨31, by simp, h⟩
      · exact ⟨481, by simp, h⟩
      · exact ⟨510, by simp, h⟩
      · exact ⟨3618, by simp, h⟩
      · exact ⟨3645, by simp, h⟩
      · exact ⟨4035, by simp, h⟩
      · exact ⟨4060, by simp, h⟩
      · exact ⟨12868, by simp, h⟩
      · exact ⟨12891, by simp, h⟩
      · exact ⟨13221, by simp, h⟩
      · exact ⟨13242, by simp, h⟩
      · exact ⟨15462, by simp, h⟩
      · exact ⟨15481, by simp, h⟩
      · exact ⟨15751, by simp, h⟩
      · exact ⟨15768, by simp, h⟩
      · exact ⟨21640, by simp, h⟩
      · exact ⟨21655, by simp, h⟩
      · exact ⟨21865, by simp, h⟩
      · exact ⟨21878, by simp, h⟩
      · exact ⟨23210, by simp, h⟩
      · exact ⟨23221, by simp, h⟩
      · exact ⟨23371, by simp, h⟩
      · exact ⟨23380, by simp, h⟩
      · exact ⟨26316, by simp, h⟩
      · exact ⟨26323, by simp, h⟩
      · exact ⟨26413, by simp, h⟩
      · exact ⟨26418, by simp, h⟩
      · exact ⟨26862, by simp, h⟩
      · exact ⟨26865, by simp, h⟩
      · exact ⟨26895, by simp, h⟩
      · exact ⟨26896, by simp, h⟩
    · rintro ⟨bm, hbm, hm⟩
      rcases hbm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Nat.and_zero] at hm; simp [hm.symm]
      all_goals (simp only [beq_iff_eq, hm, true_or, or_true])
  rw [h1, ← bipMaskList_eq]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hm⟩; exact ⟨c, hc, hm⟩
  · rintro ⟨c, hc, hm⟩; exact ⟨bipMask c, ⟨c, hc, rfl⟩, hm⟩

private lemma bipMask_testBit_iff (c : ℕ) (i : Fin 15) :
    (bipMask c).testBit i.val = true ↔ c.testBit (edgePair i).1.val ≠ c.testBit (edgePair i).2.val := by
  unfold bipMask
  simp only [shift_and_one_eq_testBit]
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 15),
      ((if b0.toNat != b1.toNat then 1 else 0) + (if b0.toNat != b2.toNat then 2 else 0) +
       (if b0.toNat != b3.toNat then 4 else 0) + (if b0.toNat != b4.toNat then 8 else 0) +
       (if b0.toNat != b5.toNat then 16 else 0) + (if b1.toNat != b2.toNat then 32 else 0) +
       (if b1.toNat != b3.toNat then 64 else 0) + (if b1.toNat != b4.toNat then 128 else 0) +
       (if b1.toNat != b5.toNat then 256 else 0) + (if b2.toNat != b3.toNat then 512 else 0) +
       (if b2.toNat != b4.toNat then 1024 else 0) + (if b2.toNat != b5.toNat then 2048 else 0) +
       (if b3.toNat != b4.toNat then 4096 else 0) + (if b3.toNat != b5.toNat then 8192 else 0) +
       (if b4.toNat != b5.toNat then 16384 else 0)).testBit j.val =
      (![b0 != b1, b0 != b2, b0 != b3, b0 != b4, b0 != b5,
         b1 != b2, b1 != b3, b1 != b4, b1 != b5,
         b2 != b3, b2 != b4, b2 != b5,
         b3 != b4, b3 != b5, b4 != b5] j) := by
    intro b0 b1 b2 b3 b4 b5 j
    have hbit0 : ∀ (b : Bool) (n : ℕ), (b.toNat + 2 * n).testBit 0 = b := by
      intro b n; cases b <;> simp [Nat.testBit_zero, Nat.mul_add_mod]
    have hbitS : ∀ (b : Bool) (n k : ℕ), (b.toNat + 2 * n).testBit (k + 1) = n.testBit k := by
      intro b n k; cases b <;> simp [Nat.testBit_succ, Nat.add_mul_div_left]
    have hne : ∀ x y : Bool, (if x.toNat != y.toNat then 1 else 0) = (x != y).toNat := by
      intro x y; cases x <;> cases y <;> decide
    have hne' : ∀ (x y : Bool) (p : ℕ), (if x.toNat != y.toNat then p else 0) = p * (x != y).toNat := by
      intro x y p; cases x <;> cases y <;> simp
    rw [hne, hne', hne', hne', hne', hne', hne', hne', hne', hne', hne', hne', hne', hne', hne']
    have hpack :
        (b0 != b1).toNat + 2 * (b0 != b2).toNat + 4 * (b0 != b3).toNat + 8 * (b0 != b4).toNat +
        16 * (b0 != b5).toNat + 32 * (b1 != b2).toNat + 64 * (b1 != b3).toNat +
        128 * (b1 != b4).toNat + 256 * (b1 != b5).toNat + 512 * (b2 != b3).toNat +
        1024 * (b2 != b4).toNat + 2048 * (b2 != b5).toNat + 4096 * (b3 != b4).toNat +
        8192 * (b3 != b5).toNat + 16384 * (b4 != b5).toNat =
        (b0 != b1).toNat + 2 * ((b0 != b2).toNat + 2 * ((b0 != b3).toNat + 2 * ((b0 != b4).toNat +
        2 * ((b0 != b5).toNat + 2 * ((b1 != b2).toNat + 2 * ((b1 != b3).toNat + 2 * ((b1 != b4).toNat +
        2 * ((b1 != b5).toNat + 2 * ((b2 != b3).toNat + 2 * ((b2 != b4).toNat + 2 * ((b2 != b5).toNat +
        2 * ((b3 != b4).toNat + 2 * ((b3 != b5).toNat + 2 * (b4 != b5).toNat))))))))))))) := by ring
    rw [hpack]
    fin_cases j <;> simp [hbit0, hbitS, Nat.testBit_zero]
    cases (b4 != b5) <;> decide
  rw [hbit]
  fin_cases i <;> simp [edgePair]

private lemma isBip6_iff {m : ℕ} (hm : m < 32768) :
    isBip6 m = true ↔ (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).IsBipartite := by
  rw [isBip6_iff_exists_bipMask]
  constructor
  · rintro ⟨c, _, hc⟩
    rw [and_eq_left_iff_testBit] at hc
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 6 => if c.testBit v.val then 1 else 0) (fun {u v} huv => ?_)⟩
    obtain ⟨i, hi, heq⟩ := (adj_maskToEdges_iff m u v).mp huv
    have hbm := (bipMask_testBit_iff c i).mp (hc i.val hi)
    rw [edgeAt, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      cases a : c.testBit (edgePair i).1.val <;> cases b : c.testBit (edgePair i).2.val <;>
        simp_all
    · rw [← h1, ← h2]
      cases a : c.testBit (edgePair i).1.val <;> cases b : c.testBit (edgePair i).2.val <;>
        simp_all
  · rintro ⟨col⟩
    let f (v : Fin 6) : Bool := decide (col v ≠ col 5)
    let c : ℕ :=
      (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat + 16 * (f 4).toNat
    have hclt : c < 32 := by dsimp [c]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide
    have hbit0 : ∀ (b : Bool) (n : ℕ), (b.toNat + 2 * n).testBit 0 = b := by
      intro b n; cases b <;> simp [Nat.testBit_zero, Nat.mul_add_mod]
    have hbitS : ∀ (b : Bool) (n k : ℕ), (b.toNat + 2 * n).testBit (k + 1) = n.testBit k := by
      intro b n k; cases b <;> simp [Nat.testBit_succ, Nat.add_mul_div_left]
    have hctb : ∀ v : Fin 6, c.testBit v.val = f v := fun v => by
      have hce : c = (f 0).toNat + 2 * ((f 1).toNat + 2 * ((f 2).toNat + 2 * ((f 3).toNat + 2 * (f 4).toNat))) := by
        dsimp [c]; ring
      rw [hce]
      fin_cases v <;> simp only [hbit0, hbitS, Nat.testBit_zero]
      · rfl
      · rfl
      · rfl
      · rfl
      · cases h4 : f 4 <;> simp [show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, h4]
      · rw [show (⟨5, by omega⟩ : Fin 6) = 5 from rfl]
        have h5 : f 5 = false := by simp [f]
        rw [h5, Nat.testBit_eq_decide_div_mod_eq]
        cases f 4 <;> decide
    refine ⟨c, hclt, (and_eq_left_iff_testBit m (bipMask c)).mpr fun k hk => ?_⟩
    have hklt : k < 15 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hm : m < 2 ^ 15)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 15 ≤ k)))
      rw [hk] at this; exact Bool.false_ne_true this.symm
    rw [show k = (⟨k, hklt⟩ : Fin 15).val from rfl, bipMask_testBit_iff, hctb, hctb]
    have hadj : (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).Adj
        (edgePair ⟨k, hklt⟩).1 (edgePair ⟨k, hklt⟩).2 :=
      (adj_maskToEdges_iff m _ _).mpr ⟨⟨k, hklt⟩, hk, rfl⟩
    have hvalid := col.valid hadj
    dsimp [f]
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → decide (x ≠ z) ≠ decide (y ≠ z) := by decide
    exact hfin2 _ _ _ hvalid

/-- Bitmask of closed neighborhood of vertex `v` in graph `m`. -/
def adjOf (m : ℕ) (v : ℕ) : ℕ :=
  match v with
  | 0 => 1 ||| ((m &&& 1) <<< 1) ||| (((m >>> 1) &&& 1) <<< 2) ||| (((m >>> 2) &&& 1) <<< 3) ||| (((m >>> 3) &&& 1) <<< 4) ||| (((m >>> 4) &&& 1) <<< 5)
  | 1 => 2 ||| (m &&& 1) ||| (((m >>> 5) &&& 1) <<< 2) ||| (((m >>> 6) &&& 1) <<< 3) ||| (((m >>> 7) &&& 1) <<< 4) ||| (((m >>> 8) &&& 1) <<< 5)
  | 2 => 4 ||| ((m >>> 1) &&& 1) ||| (((m >>> 5) &&& 1) <<< 1) ||| (((m >>> 9) &&& 1) <<< 3) ||| (((m >>> 10) &&& 1) <<< 4) ||| (((m >>> 11) &&& 1) <<< 5)
  | 3 => 8 ||| ((m >>> 2) &&& 1) ||| (((m >>> 6) &&& 1) <<< 1) ||| (((m >>> 9) &&& 1) <<< 2) ||| (((m >>> 12) &&& 1) <<< 4) ||| (((m >>> 13) &&& 1) <<< 5)
  | 4 => 16 ||| ((m >>> 3) &&& 1) ||| (((m >>> 7) &&& 1) <<< 1) ||| (((m >>> 10) &&& 1) <<< 2) ||| (((m >>> 12) &&& 1) <<< 3) ||| (((m >>> 14) &&& 1) <<< 5)
  | _ => 32 ||| ((m >>> 4) &&& 1) ||| (((m >>> 8) &&& 1) <<< 1) ||| (((m >>> 11) &&& 1) <<< 2) ||| (((m >>> 13) &&& 1) <<< 3) ||| (((m >>> 14) &&& 1) <<< 4)

private lemma testBit_shift_and_one (m i w k : ℕ) :
    (((m >>> i) &&& 1) <<< w).testBit k = (decide (k = w) && m.testBit i) := by
  rw [shift_and_one_eq_testBit]
  cases h : m.testBit i
  · simp
  · simp only [Bool.toNat_true, Bool.and_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hwk : w = k
    · subst hwk; simp
    · simp [hwk, Ne.symm hwk]

private lemma adjOf_lt64 (m : ℕ) (v : Fin 6) : adjOf m v.val < 64 := by
  have hb : ∀ i, ((m >>> i) &&& 1) ≤ 1 := fun i => Nat.and_le_right
  have hsw : ∀ (x w : ℕ), w ≤ 5 → (x % 2) <<< w < 64 := fun x w hw => by
    rw [Nat.shiftLeft_eq]
    have h1 : x % 2 ≤ 1 := by omega
    have h2 : 2 ^ w ≤ 32 := Nat.pow_le_pow_right (by norm_num) hw
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by norm_num)
  have hm2 : ∀ x : ℕ, x % 2 < 64 := fun x => by omega
  have hlt : ∀ a b c d e f : ℕ, a < 64 → b < 64 → c < 64 → d < 64 → e < 64 → f < 64 →
      (a ||| b ||| c ||| d ||| e ||| f) < 64 := fun a b c d e f ha hb hc hd he hf => by
    change (a ||| b ||| c ||| d ||| e ||| f) < 2 ^ 6
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc) hd) he) hf
  fin_cases v <;> simp only [adjOf, Nat.and_one_is_mod]
  all_goals
    apply hlt <;>
      first | decide | exact hm2 _ | exact hsw _ _ (by decide)

private lemma adjOf_testBit_self (m : ℕ) (v : Fin 6) :
    (adjOf m v.val).testBit v.val = true := by
  fin_cases v <;> simp only [adjOf, Nat.testBit_or, Bool.or_eq_true] <;>
    simp [show (1 : ℕ).testBit 0 = true by decide,
          show (2 : ℕ).testBit 1 = true by decide,
          show (4 : ℕ).testBit 2 = true by decide,
          show (8 : ℕ).testBit 3 = true by decide,
          show (16 : ℕ).testBit 4 = true by decide,
          show (32 : ℕ).testBit 5 = true by decide]

private lemma adjOf_testBit_edge (m : ℕ) (k : Fin 15) :
    (adjOf m (edgePair k).1.val).testBit (edgePair k).2.val = m.testBit k.val ∧
    (adjOf m (edgePair k).2.val).testBit (edgePair k).1.val = m.testBit k.val := by
  have hmod0 : ∀ (x j : ℕ), (x % 2).testBit j = (decide (j = 0) && x.testBit 0) := by
    intro x j; cases j with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp only [Nat.testBit_succ, decide_eq_false (Nat.succ_ne_zero k), Bool.false_and]
      have : x % 2 / 2 = 0 := by omega
      rw [this, Nat.zero_testBit]
  have ha : ∀ (x i w j : ℕ), (((x >>> i) &&& 1) <<< w).testBit j = (decide (j = w) && x.testBit i) :=
    testBit_shift_and_one
  have hb : ∀ (x w j : ℕ), ((x &&& 1) <<< w).testBit j = (decide (j = w) && x.testBit 0) :=
    fun x w j => by simpa using testBit_shift_and_one x 0 w j
  have hc : ∀ (x i j : ℕ), ((x >>> i) &&& 1).testBit j = (decide (j = 0) && x.testBit i) :=
    fun x i j => by simpa using testBit_shift_and_one x i 0 j
  have hd : ∀ (x j : ℕ), (x &&& 1).testBit j = (decide (j = 0) && x.testBit 0) :=
    fun x j => by simpa using testBit_shift_and_one x 0 0 j
  fin_cases k <;>
    constructor <;>
    (simp only [edgePair, adjOf, Nat.testBit_or, ha, hb, hc, hd];
     simp [hmod0,
           show ∀ j, (1 : ℕ).testBit j = decide (0 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 0) (m := j),
           show ∀ j, (2 : ℕ).testBit j = decide (1 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 1) (m := j),
           show ∀ j, (4 : ℕ).testBit j = decide (2 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 2) (m := j),
           show ∀ j, (8 : ℕ).testBit j = decide (3 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 3) (m := j),
           show ∀ j, (16 : ℕ).testBit j = decide (4 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 4) (m := j),
           show ∀ j, (32 : ℕ).testBit j = decide (5 = j) from fun j => by simpa using Nat.testBit_two_pow (n := 5) (m := j)])

private lemma adjOf_testBit_iff (m : ℕ) (v w : Fin 6) :
    (adjOf m v.val).testBit w.val = true ↔
      v = w ∨ (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).Adj v w := by
  by_cases hvw : v = w
  · subst hvw; simp [adjOf_testBit_self]
  · rw [adj_maskToEdges_iff]
    obtain ⟨k, hk⟩ := (mem_allEdges_iff_exists_edgeAt s(v, w)).mp (by rw [mem_allEdges, Sym2.mk_isDiag_iff]; exact hvw)
    have hRHS : (∃ i : Fin 15, m.testBit i.val = true ∧ edgeAt i = s(v, w)) ↔ m.testBit k.val = true :=
      ⟨fun ⟨i, hi, he⟩ => by rwa [edgeAt_injective (he.trans hk.symm)] at hi,
       fun h => ⟨k, h, hk⟩⟩
    have hLHS : (adjOf m v.val).testBit w.val = m.testBit k.val := by
      have heq := hk; rw [edgeAt, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact (adjOf_testBit_edge m k).1
      · rw [← h1, ← h2]; exact (adjOf_testBit_edge m k).2
    simp [hvw, hRHS, hLHS]

def step6 (a0 a1 a2 a3 a4 a5 s : ℕ) : ℕ :=
  s ||| (if s &&& 1 != 0 then a0 else 0) ||| (if s &&& 2 != 0 then a1 else 0) |||
  (if s &&& 4 != 0 then a2 else 0) ||| (if s &&& 8 != 0 then a3 else 0) |||
  (if s &&& 16 != 0 then a4 else 0) ||| (if s &&& 32 != 0 then a5 else 0)

def cl6 (a0 a1 a2 a3 a4 a5 s0 : ℕ) : ℕ :=
  let s1 := step6 a0 a1 a2 a3 a4 a5 s0
  if s1 == s0 || s1 == 63 then s1 else
  let s2 := step6 a0 a1 a2 a3 a4 a5 s1
  if s2 == s1 || s2 == 63 then s2 else
  let s3 := step6 a0 a1 a2 a3 a4 a5 s2
  if s3 == s2 || s3 == 63 then s3 else
  let s4 := step6 a0 a1 a2 a3 a4 a5 s3
  if s4 == s3 || s4 == 63 then s4 else
  step6 a0 a1 a2 a3 a4 a5 s4

def rank6 (m : ℕ) : ℕ :=
  let a0 := adjOf m 0; let a1 := adjOf m 1; let a2 := adjOf m 2
  let a3 := adjOf m 3; let a4 := adjOf m 4; let a5 := adjOf m 5
  let seen0 := cl6 a0 a1 a2 a3 a4 a5 1
  if seen0 == 63 then 5 else
  let seen1 := if seen0 &&& 2 != 0 then seen0 else seen0 ||| cl6 a0 a1 a2 a3 a4 a5 2
  let nc1 := if seen0 &&& 2 != 0 then 1 else 2
  if seen1 == 63 then 6 - nc1 else
  let seen2 := if seen1 &&& 4 != 0 then seen1 else seen1 ||| cl6 a0 a1 a2 a3 a4 a5 4
  let nc2 := if seen1 &&& 4 != 0 then nc1 else nc1 + 1
  if seen2 == 63 then 6 - nc2 else
  let seen3 := if seen2 &&& 8 != 0 then seen2 else seen2 ||| cl6 a0 a1 a2 a3 a4 a5 8
  let nc3 := if seen2 &&& 8 != 0 then nc2 else nc2 + 1
  if seen3 == 63 then 6 - nc3 else
  let seen4 := if seen3 &&& 16 != 0 then seen3 else seen3 ||| cl6 a0 a1 a2 a3 a4 a5 16
  let nc4 := if seen3 &&& 16 != 0 then nc3 else nc3 + 1
  if seen4 == 63 then 6 - nc4 else
  6 - (nc4 + 1)

private lemma and_two_pow_bne_zero (s k : ℕ) :
    ((s &&& (2 ^ k)) != 0) = true ↔ s.testBit k = true := by
  rw [bne_iff_ne, ne_eq, Nat.eq_iff_testBit_eq]; push Not
  constructor
  · rintro ⟨j, hj⟩
    rw [Nat.zero_testBit, Bool.ne_false_iff, Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true] at hj
    have hkj : k = j := by simpa using hj.2
    exact hkj ▸ hj.1
  · intro ht; refine ⟨k, ?_⟩
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_two_pow_self, ht]; decide

private lemma step6_lt64 {a0 a1 a2 a3 a4 a5 s : ℕ}
    (h0 : a0 < 64) (h1 : a1 < 64) (h2 : a2 < 64) (h3 : a3 < 64) (h4 : a4 < 64) (h5 : a5 < 64)
    (hs : s < 64) : step6 a0 a1 a2 a3 a4 a5 s < 64 := by
  unfold step6; change _ < 2 ^ 6
  repeat (apply Nat.or_lt_two_pow)
  all_goals first | exact hs | (split_ifs <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | norm_num)

private lemma step6_63 {a0 a1 a2 a3 a4 a5 : ℕ}
    (h0 : a0 < 64) (h1 : a1 < 64) (h2 : a2 < 64) (h3 : a3 < 64) (h4 : a4 < 64) (h5 : a5 < 64) :
    step6 a0 a1 a2 a3 a4 a5 63 = 63 := by
  have hlt := step6_lt64 h0 h1 h2 h3 h4 h5 (by norm_num : 63 < 64)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 6
  · have h63 : (63 : ℕ).testBit k = true := by
      have : ∀ j : Fin 6, (63 : ℕ).testBit j.val = true := by decide
      exact this ⟨k, hk⟩
    unfold step6
    simp only [Nat.testBit_or, h63, Bool.true_or]
  · have hf1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hlt : _ < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k)))
    have hf2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k)))
    rw [hf1, hf2]

private lemma cl6_eq_iter5 {a0 a1 a2 a3 a4 a5 s0 : ℕ}
    (h0 : a0 < 64) (h1 : a1 < 64) (h2 : a2 < 64) (h3 : a3 < 64) (h4 : a4 < 64) (h5 : a5 < 64) :
    cl6 a0 a1 a2 a3 a4 a5 s0 = (step6 a0 a1 a2 a3 a4 a5)^[5] s0 := by
  set f := step6 a0 a1 a2 a3 a4 a5
  have hf63 : f 63 = 63 := step6_63 h0 h1 h2 h3 h4 h5
  have hfix : ∀ n x, f x = x → f^[n] x = x := fun n x hx => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hx, ih]
  unfold cl6
  dsimp only
  have hstep1 : f^[5] s0 = f^[4] (f s0) := Function.iterate_succ_apply f 4 s0
  rw [hstep1]
  by_cases c1 : (f s0 == s0 || f s0 == 63) = true
  · rw [if_pos c1]
    simp only [Bool.or_eq_true, beq_iff_eq] at c1
    rcases c1 with h | h
    · have : f (f s0) = f s0 := congrArg f h
      exact (hfix 4 (f s0) this).symm
    · change f s0 = f^[4] (f s0); rw [h, hfix 4 63 hf63]
  · rw [if_neg c1]
    change (if (f (f s0) == f s0 || f (f s0) == 63) = true then f (f s0) else _) = f^[4] (f s0)
    rw [Function.iterate_succ_apply f 3 (f s0)]
    by_cases c2 : (f (f s0) == f s0 || f (f s0) == 63) = true
    · rw [if_pos c2]
      simp only [Bool.or_eq_true, beq_iff_eq] at c2
      rcases c2 with h | h
      · have : f (f (f s0)) = f (f s0) := congrArg f h
        exact (hfix 3 _ this).symm
      · rw [h, hfix 3 63 hf63]
    · rw [if_neg c2]
      change (if (f (f (f s0)) == f (f s0) || f (f (f s0)) == 63) = true then f (f (f s0)) else _) = f^[3] (f (f s0))
      rw [Function.iterate_succ_apply f 2 (f (f s0))]
      by_cases c3 : (f (f (f s0)) == f (f s0) || f (f (f s0)) == 63) = true
      · rw [if_pos c3]
        simp only [Bool.or_eq_true, beq_iff_eq] at c3
        rcases c3 with h | h
        · have : f (f (f (f s0))) = f (f (f s0)) := congrArg f h
          exact (hfix 2 _ this).symm
        · rw [h, hfix 2 63 hf63]
      · rw [if_neg c3]
        change (if (f (f (f (f s0))) == f (f (f s0)) || f (f (f (f s0))) == 63) = true then f (f (f (f s0))) else f (f (f (f (f s0))))) = f^[2] (f (f (f s0)))
        rw [Function.iterate_succ_apply f 1 (f (f (f s0)))]
        by_cases c4 : (f (f (f (f s0))) == f (f (f s0)) || f (f (f (f s0))) == 63) = true
        · rw [if_pos c4]
          simp only [Bool.or_eq_true, beq_iff_eq] at c4
          rcases c4 with h | h
          · have : f (f (f (f (f s0)))) = f (f (f (f s0))) := congrArg f h
            exact (hfix 1 _ this).symm
          · rw [h, hfix 1 63 hf63]
        · rw [if_neg c4]; rfl

private lemma cl6_lt64 {a0 a1 a2 a3 a4 a5 s0 : ℕ}
    (h0 : a0 < 64) (h1 : a1 < 64) (h2 : a2 < 64) (h3 : a3 < 64) (h4 : a4 < 64) (h5 : a5 < 64)
    (hs : s0 < 64) : cl6 a0 a1 a2 a3 a4 a5 s0 < 64 := by
  rw [cl6_eq_iter5 h0 h1 h2 h3 h4 h5]
  have : ∀ n, (step6 a0 a1 a2 a3 a4 a5)^[n] s0 < 64 := fun n => by
    induction n with
    | zero => exact hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact step6_lt64 h0 h1 h2 h3 h4 h5 ih
  exact this 5

private lemma cl6_testBit_iff_reachable (m : ℕ) (u v : Fin 6) :
    (cl6 (adjOf m 0) (adjOf m 1) (adjOf m 2) (adjOf m 3) (adjOf m 4) (adjOf m 5) (2 ^ u.val)).testBit v.val = true ↔
      (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).Reachable u v := by
  set G := SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))
  set f := step6 (adjOf m 0) (adjOf m 1) (adjOf m 2) (adjOf m 3) (adjOf m 4) (adjOf m 5)
  have hf_tb : ∀ (s : ℕ) (w : Fin 6),
      (f s).testBit w.val = true ↔ s.testBit w.val = true ∨ ∃ z : Fin 6, s.testBit z.val = true ∧ G.Adj z w := by
    intro s w
    dsimp [f, step6]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    have hbranch : ∀ (z : Fin 6),
        (if (s &&& 2 ^ z.val != 0) = true then adjOf m z.val else 0).testBit w.val = true ↔
          s.testBit z.val = true ∧ (z = w ∨ G.Adj z w) := fun z => by
      by_cases hz : s.testBit z.val = true
      · rw [if_pos ((and_two_pow_bne_zero s z.val).mpr hz), adjOf_testBit_iff]
        exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
      · have hnb : ¬ ((s &&& 2 ^ z.val != 0) = true) := fun h => hz ((and_two_pow_bne_zero s z.val).mp h)
        rw [if_neg hnb, Nat.zero_testBit]; simp [hz]
    have h0' := hbranch 0; have h1' := hbranch 1; have h2' := hbranch 2
    have h3' := hbranch 3; have h4' := hbranch 4; have h5' := hbranch 5
    constructor
    · rintro ((((((hs | h) | h) | h) | h) | h) | h)
      · exact Or.inl hs
      · rcases h0'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨0, hz, ha⟩
      · rcases h1'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨1, hz, ha⟩
      · rcases h2'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨2, hz, ha⟩
      · rcases h3'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨3, hz, ha⟩
      · rcases h4'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨4, hz, ha⟩
      · rcases h5'.mp h with ⟨hz, rfl | ha⟩; exact Or.inl hz; exact Or.inr ⟨5, hz, ha⟩
    · rintro (hs | ⟨z, hz, ha⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs)))))
      · fin_cases z
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0'.mpr ⟨hz, Or.inr ha⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1'.mpr ⟨hz, Or.inr ha⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (h2'.mpr ⟨hz, Or.inr ha⟩))))
        · exact Or.inl (Or.inl (Or.inr (h3'.mpr ⟨hz, Or.inr ha⟩)))
        · exact Or.inl (Or.inr (h4'.mpr ⟨hz, Or.inr ha⟩))
        · exact Or.inr (h5'.mpr ⟨hz, Or.inr ha⟩)
  have hiter : ∀ (n : ℕ) (w : Fin 6),
      (f^[n] (2 ^ u.val)).testBit w.val = true ↔ ∃ p : G.Walk u w, p.length ≤ n := by
    intro n
    induction n with
    | zero =>
      intro w
      simp only [Function.iterate_zero, id_eq, Nat.testBit_two_pow, Nat.le_zero]
      constructor
      · intro h; have heq : u = w := Fin.ext (by simpa using h); subst heq; exact ⟨.nil, rfl⟩
      · rintro ⟨p, hp⟩; cases p with
        | nil => simp
        | cons _ _ => simp at hp
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', hf_tb]
      constructor
      · rintro (h | ⟨z, hz, ha⟩)
        · obtain ⟨p, hp⟩ := (ih w).mp h; exact ⟨p, by omega⟩
        · obtain ⟨p, hp⟩ := (ih z).mp hz; exact ⟨p.concat ha, by simp; omega⟩
      · rintro ⟨p, hp⟩
        cases hr : p.reverse with
        | nil =>
          have hp0 : p.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hr; simpa using this
          cases p with
          | nil => exact Or.inl ((ih _).mpr ⟨.nil, by simp⟩)
          | cons _ _ => simp at hp0
        | @cons _ z _ ha q =>
          have hql : q.length ≤ n := by
            have := congrArg SimpleGraph.Walk.length hr; simp at this; omega
          exact Or.inr ⟨z, (ih z).mpr ⟨q.reverse, by simpa using hql⟩, ha.symm⟩
  have hcl_eq : cl6 (adjOf m (0 : Fin 6).val) (adjOf m (1 : Fin 6).val) (adjOf m (2 : Fin 6).val)
      (adjOf m (3 : Fin 6).val) (adjOf m (4 : Fin 6).val) (adjOf m (5 : Fin 6).val) (2 ^ u.val) =
      f^[5] (2 ^ u.val) :=
    cl6_eq_iter5 (adjOf_lt64 m 0) (adjOf_lt64 m 1) (adjOf_lt64 m 2) (adjOf_lt64 m 3) (adjOf_lt64 m 4) (adjOf_lt64 m 5)
  change (cl6 (adjOf m (0 : Fin 6).val) (adjOf m (1 : Fin 6).val) (adjOf m (2 : Fin 6).val)
    (adjOf m (3 : Fin 6).val) (adjOf m (4 : Fin 6).val) (adjOf m (5 : Fin 6).val) (2 ^ u.val)).testBit v.val = true ↔
    G.Reachable u v
  rw [hcl_eq, hiter 5 v]
  constructor
  · rintro ⟨p, _⟩; exact ⟨p⟩
  · rintro ⟨p⟩
    refine ⟨p.toPath.val, ?_⟩
    have hnod := p.toPath.property.support_nodup
    have hlen : p.toPath.val.support.length ≤ 6 :=
      (List.Nodup.length_le_card hnod).trans_eq (Fintype.card_fin 6)
    have hs := p.toPath.val.length_support
    omega

private lemma eq_63_iff_all_bits {s : ℕ} (hs : s < 64) :
    s = 63 ↔ ∀ v : Fin 6, s.testBit v.val = true := by
  constructor
  · rintro rfl v; fin_cases v <;> decide
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · have h1 := hall ⟨k, hk⟩
      have h2 : (63 : ℕ).testBit k = true := by
        have : ∀ j : Fin 6, (63 : ℕ).testBit j.val = true := by decide
        exact this ⟨k, hk⟩
      rw [h1, h2]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hs : s < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private lemma rank6_eq_graphRank (m : ℕ) :
    rank6 m = graphRank (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))) := by
  set G := SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c (k : Fin 6) : ℕ :=
    cl6 (adjOf m 0) (adjOf m 1) (adjOf m 2) (adjOf m 3) (adjOf m 4) (adjOf m 5) (2 ^ k.val)
  have hclt : ∀ k : Fin 6, c k < 64 := fun k =>
    cl6_lt64 (adjOf_lt64 m 0) (adjOf_lt64 m 1) (adjOf_lt64 m 2) (adjOf_lt64 m 3) (adjOf_lt64 m 4) (adjOf_lt64 m 5)
      (by fin_cases k <;> norm_num)
  have hctb : ∀ u v : Fin 6, (c u).testBit v.val = true ↔ G.Reachable u v :=
    fun u v => cl6_testBit_iff_reachable m u v
  let s0 := c 0
  let s1 := if s0 &&& 2 != 0 then s0 else s0 ||| c 1
  let s2 := if s1 &&& 4 != 0 then s1 else s1 ||| c 2
  let s3 := if s2 &&& 8 != 0 then s2 else s2 ||| c 3
  let s4 := if s3 &&& 16 != 0 then s3 else s3 ||| c 4
  let n0 := 1
  let n1 := if s0 &&& 2 != 0 then n0 else n0 + 1
  let n2 := if s1 &&& 4 != 0 then n1 else n1 + 1
  let n3 := if s2 &&& 8 != 0 then n2 else n2 + 1
  let n4 := if s3 &&& 16 != 0 then n3 else n3 + 1
  let n5 := if s4 &&& 32 != 0 then n4 else n4 + 1
  let isMin (v : Fin 6) : Bool := decide (∀ u : Fin 6, u < v → ¬ G.Reachable u v)
  have htb0 : ∀ v : Fin 6, s0.testBit v.val = true ↔ ∃ u : Fin 6, u.val < (1 : Fin 6).val ∧ G.Reachable u v := by
    intro v
    have h0 : s0.testBit v.val = true ↔ G.Reachable 0 v := by
      simpa only [s0] using hctb 0 v
    rw [h0]
    exact ⟨fun h => ⟨0, by decide, h⟩, fun ⟨u, hu, hr⟩ => by have : u = 0 := Fin.ext (by omega); subst this; exact hr⟩
  have hstep : ∀ (prev : ℕ) (k : Fin 6), (0 < k.val) →
      (∀ v : Fin 6, prev.testBit v.val = true ↔ ∃ u : Fin 6, u.val < k.val ∧ G.Reachable u v) →
      (∀ v : Fin 6, (if prev &&& 2 ^ k.val != 0 then prev else prev ||| c k).testBit v.val = true ↔
        ∃ u : Fin 6, u.val ≤ k.val ∧ G.Reachable u v) ∧
      ((if prev &&& 2 ^ k.val != 0 then 0 else 1) = (isMin k).toNat) := by
    intro prev k hk hprev
    have hk_reach : (prev &&& 2 ^ k.val != 0) = true ↔ ∃ u : Fin 6, u.val < k.val ∧ G.Reachable u k := by
      rw [and_two_pow_bne_zero, hprev]
    constructor
    · intro v
      by_cases hkr : (prev &&& 2 ^ k.val != 0) = true
      · rw [if_pos hkr, hprev]
        obtain ⟨u0, hu0, hr0⟩ := hk_reach.mp hkr
        constructor
        · rintro ⟨u, hu, hr⟩; exact ⟨u, by omega, hr⟩
        · rintro ⟨u, hu, hr⟩
          by_cases he : u = k
          · subst he; exact ⟨u0, hu0, hr0.trans hr⟩
          · exact ⟨u, by have := Fin.val_ne_of_ne he; omega, hr⟩
      · rw [if_neg hkr, Nat.testBit_or, Bool.or_eq_true, hprev, hctb]
        constructor
        · rintro (⟨u, hu, hr⟩ | hr)
          · exact ⟨u, by omega, hr⟩
          · exact ⟨k, le_rfl, hr⟩
        · rintro ⟨u, hu, hr⟩
          by_cases he : u = k
          · subst he; exact Or.inr hr
          · exact Or.inl ⟨u, by have := Fin.val_ne_of_ne he; omega, hr⟩
    · dsimp [isMin]
      by_cases hkr : (prev &&& 2 ^ k.val != 0) = true
      · rw [if_pos hkr]
        obtain ⟨u0, hu0, hr0⟩ := hk_reach.mp hkr
        have : ¬ (∀ u : Fin 6, u < k → ¬ G.Reachable u k) := fun hall => hall u0 hu0 hr0
        simp [this]
      · rw [if_neg hkr]
        have : ∀ u : Fin 6, u < k → ¬ G.Reachable u k := fun u hu hr => hkr (hk_reach.mpr ⟨u, hu, hr⟩)
        simp only [decide_eq_true this]; rfl
  have ⟨htb1, hm1⟩ := hstep s0 1 (by decide) htb0
  have ⟨htb2, hm2⟩ := hstep s1 2 (by decide) (fun v => (htb1 v).trans ⟨fun ⟨u, hu, hr⟩ => ⟨u, Nat.lt_succ_of_le hu, hr⟩, fun ⟨u, hu, hr⟩ => ⟨u, Nat.le_of_lt_succ hu, hr⟩⟩)
  have ⟨htb3, hm3⟩ := hstep s2 3 (by decide) (fun v => (htb2 v).trans ⟨fun ⟨u, hu, hr⟩ => ⟨u, Nat.lt_succ_of_le hu, hr⟩, fun ⟨u, hu, hr⟩ => ⟨u, Nat.le_of_lt_succ hu, hr⟩⟩)
  have ⟨htb4, hm4⟩ := hstep s3 4 (by decide) (fun v => (htb3 v).trans ⟨fun ⟨u, hu, hr⟩ => ⟨u, Nat.lt_succ_of_le hu, hr⟩, fun ⟨u, hu, hr⟩ => ⟨u, Nat.le_of_lt_succ hu, hr⟩⟩)
  have ⟨_, hm5⟩ := hstep s4 5 (by decide) (fun v => (htb4 v).trans ⟨fun ⟨u, hu, hr⟩ => ⟨u, Nat.lt_succ_of_le hu, hr⟩, fun ⟨u, hu, hr⟩ => ⟨u, Nat.le_of_lt_succ hu, hr⟩⟩)
  have hs0_lt : s0 < 64 := hclt 0
  have hs1_lt : s1 < 64 := by dsimp [s1]; split_ifs; exact hs0_lt; change _ < 2 ^ 6; exact Nat.or_lt_two_pow hs0_lt (hclt 1)
  have hs2_lt : s2 < 64 := by dsimp [s2]; split_ifs; exact hs1_lt; change _ < 2 ^ 6; exact Nat.or_lt_two_pow hs1_lt (hclt 2)
  have hs3_lt : s3 < 64 := by dsimp [s3]; split_ifs; exact hs2_lt; change _ < 2 ^ 6; exact Nat.or_lt_two_pow hs2_lt (hclt 3)
  have hs4_lt : s4 < 64 := by dsimp [s4]; split_ifs; exact hs3_lt; change _ < 2 ^ 6; exact Nat.or_lt_two_pow hs3_lt (hclt 4)
  have hrank_eq_n5 : rank6 m = 6 - n5 := by
    have hrest : ∀ (s : ℕ) (k : Fin 6), s < 64 → s = 63 →
        (∀ v : Fin 6, s.testBit v.val = true) := fun s _ hs h63 => (eq_63_iff_all_bits hs).mp h63
    have hd1 : s0 = 63 → n5 = n0 := fun h => by
      have hall := hrest s0 0 hs0_lt h
      have a1 : (s0 &&& 2 != 0) = true := (and_two_pow_bne_zero s0 1).mpr (hall 1)
      have s1e : s1 = s0 := by dsimp [s1]; rw [if_pos a1]
      have a2 : (s1 &&& 4 != 0) = true := by rw [s1e]; exact (and_two_pow_bne_zero s0 2).mpr (hall 2)
      have s2e : s2 = s0 := by dsimp [s2]; rw [if_pos a2, s1e]
      have a3 : (s2 &&& 8 != 0) = true := by rw [s2e]; exact (and_two_pow_bne_zero s0 3).mpr (hall 3)
      have s3e : s3 = s0 := by dsimp [s3]; rw [if_pos a3, s2e]
      have a4 : (s3 &&& 16 != 0) = true := by rw [s3e]; exact (and_two_pow_bne_zero s0 4).mpr (hall 4)
      have s4e : s4 = s0 := by dsimp [s4]; rw [if_pos a4, s3e]
      have a5 : (s4 &&& 32 != 0) = true := by rw [s4e]; exact (and_two_pow_bne_zero s0 5).mpr (hall 5)
      simp [n5, n4, n3, n2, n1, a1, a2, a3, a4, a5]
    have hd2 : s1 = 63 → n5 = n1 := fun h => by
      have hall := hrest s1 1 hs1_lt h
      have a2 : (s1 &&& 4 != 0) = true := (and_two_pow_bne_zero s1 2).mpr (hall 2)
      have s2e : s2 = s1 := by dsimp [s2]; rw [if_pos a2]
      have a3 : (s2 &&& 8 != 0) = true := by rw [s2e]; exact (and_two_pow_bne_zero s1 3).mpr (hall 3)
      have s3e : s3 = s1 := by dsimp [s3]; rw [if_pos a3, s2e]
      have a4 : (s3 &&& 16 != 0) = true := by rw [s3e]; exact (and_two_pow_bne_zero s1 4).mpr (hall 4)
      have s4e : s4 = s1 := by dsimp [s4]; rw [if_pos a4, s3e]
      have a5 : (s4 &&& 32 != 0) = true := by rw [s4e]; exact (and_two_pow_bne_zero s1 5).mpr (hall 5)
      simp [n5, n4, n3, n2, a2, a3, a4, a5]
    have hd3 : s2 = 63 → n5 = n2 := fun h => by
      have hall := hrest s2 2 hs2_lt h
      have a3 : (s2 &&& 8 != 0) = true := (and_two_pow_bne_zero s2 3).mpr (hall 3)
      have s3e : s3 = s2 := by dsimp [s3]; rw [if_pos a3]
      have a4 : (s3 &&& 16 != 0) = true := by rw [s3e]; exact (and_two_pow_bne_zero s2 4).mpr (hall 4)
      have s4e : s4 = s2 := by dsimp [s4]; rw [if_pos a4, s3e]
      have a5 : (s4 &&& 32 != 0) = true := by rw [s4e]; exact (and_two_pow_bne_zero s2 5).mpr (hall 5)
      simp [n5, n4, n3, a3, a4, a5]
    have hd4 : s3 = 63 → n5 = n3 := fun h => by
      have hall := hrest s3 3 hs3_lt h
      have a4 : (s3 &&& 16 != 0) = true := (and_two_pow_bne_zero s3 4).mpr (hall 4)
      have s4e : s4 = s3 := by dsimp [s4]; rw [if_pos a4]
      have a5 : (s4 &&& 32 != 0) = true := by rw [s4e]; exact (and_two_pow_bne_zero s3 5).mpr (hall 5)
      simp [n5, n4, a4, a5]
    have hd5 : s4 = 63 → n5 = n4 := fun h => by
      have hall := hrest s4 4 hs4_lt h
      have a5 : (s4 &&& 32 != 0) = true := (and_two_pow_bne_zero s4 5).mpr (hall 5)
      simp [n5, a5]
    unfold rank6
    change (if (s0 == 63) = true then 5 else
            if (s1 == 63) = true then 6 - n1 else
            if (s2 == 63) = true then 6 - n2 else
            if (s3 == 63) = true then 6 - n3 else
            if (s4 == 63) = true then 6 - n4 else 6 - (n4 + 1)) = 6 - n5
    by_cases e0 : s0 = 63
    · rw [if_pos (beq_iff_eq.mpr e0), hd1 e0]; dsimp [n0]
    · rw [if_neg (by simpa using e0)]
      by_cases e1 : s1 = 63
      · rw [if_pos (beq_iff_eq.mpr e1), hd2 e1]
      · rw [if_neg (by simpa using e1)]
        by_cases e2 : s2 = 63
        · rw [if_pos (beq_iff_eq.mpr e2), hd3 e2]
        · rw [if_neg (by simpa using e2)]
          by_cases e3 : s3 = 63
          · rw [if_pos (beq_iff_eq.mpr e3), hd4 e3]
          · rw [if_neg (by simpa using e3)]
            by_cases e4 : s4 = 63
            · rw [if_pos (beq_iff_eq.mpr e4), hd5 e4]
            · rw [if_neg (by simpa using e4)]
              have ha5 : ¬ ((s4 &&& 32 != 0) = true) := fun h => by
                apply e4; refine (eq_63_iff_all_bits hs4_lt).mpr fun v => ?_
                have htb4' := (htb4 v).mpr
                by_cases hv5 : v = 5
                · subst hv5; exact (and_two_pow_bne_zero s4 5).mp h
                · have hv4 : v.val ≤ 4 := by have := v.isLt; have := Fin.val_ne_of_ne hv5; omega
                  exact htb4' ⟨v, hv4, SimpleGraph.Reachable.refl v⟩
              simp [n5, ha5]
  have hn5_eq_mins : n5 = (Finset.univ.filter (fun v : Fin 6 => isMin v = true)).card := by
    have hcard : (Finset.univ.filter (fun v : Fin 6 => isMin v = true)).card =
        ∑ v : Fin 6, (isMin v).toNat := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by cases isMin v <;> simp
    rw [hcard, Fin.sum_univ_six]
    have hm0 : (isMin 0).toNat = 1 := by dsimp [isMin]; simp
    have h1 : n1 = n0 + (isMin 1).toNat := by
      have := hm1; dsimp [n1]; by_cases h : (s0 &&& 2 != 0) = true <;> simp_all
    have h2 : n2 = n1 + (isMin 2).toNat := by
      have := hm2; dsimp [n2]; by_cases h : (s1 &&& 4 != 0) = true <;> simp_all
    have h3 : n3 = n2 + (isMin 3).toNat := by
      have := hm3; dsimp [n3]; by_cases h : (s2 &&& 8 != 0) = true <;> simp_all
    have h4 : n4 = n3 + (isMin 4).toNat := by
      have := hm4; dsimp [n4]; by_cases h : (s3 &&& 16 != 0) = true <;> simp_all
    have h5 : n5 = n4 + (isMin 5).toNat := by
      have := hm5; dsimp [n5]; by_cases h : (s4 &&& 32 != 0) = true <;> simp_all
    omega
  have hmins_eq_cc : (Finset.univ.filter (fun v : Fin 6 => isMin v = true)).card =
      Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun v _ => G.connectedComponentMk v) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v1 h1 v2 h2 hEq
      have hm1' : ∀ u : Fin 6, u < v1 → ¬ G.Reachable u v1 := by
        have := (Finset.mem_filter.mp h1).2; simpa [isMin] using this
      have hm2' : ∀ u : Fin 6, u < v2 → ¬ G.Reachable u v2 := by
        have := (Finset.mem_filter.mp h2).2; simpa [isMin] using this
      have hreach : G.Reachable v1 v2 := SimpleGraph.ConnectedComponent.exact hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2' v1 hlt hreach
      · exact hm1' v2 hgt hreach.symm
    · intro cc _
      let S : Finset (Fin 6) := Finset.univ.filter (fun v => G.connectedComponentMk v = cc)
      have hSne : S.Nonempty := by
        obtain ⟨v, hv⟩ := cc.exists_rep
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      let vmin := S.min' hSne
      refine ⟨vmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2⟩
      simp only [isMin, decide_eq_true_eq]
      intro u hu hr
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.sound hr).trans (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2⟩
      exact absurd (Finset.min'_le S u huS) (not_le_of_gt hu)
  rw [hrank_eq_n5, hn5_eq_mins, hmins_eq_cc]
  unfold graphRank; simp

private lemma isAcyclic_maskToEdges_iff (m : ℕ) :
    (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).IsAcyclic ↔
      pop15 m = rank6 m := by
  have hnc : (SimpleGraph.fromEdgeSet (maskToEdges m : Set (Sym2 (Fin 6)))).edgeSet.ncard = pop15 m := by
    rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges (maskToEdges_subset m), maskToEdges_card]
  rw [rank6_eq_graphRank, ← hnc]
  exact ⟨fun hA => (graphRank_eq_ncard_edgeSet_of_acyclic hA).symm,
    isAcyclic_of_ncard_edgeSet_eq_graphRank⟩

/-! ### Section 3: Packed 14-counter pure-kernel summation over all `32768` graphs -/

/-- Packs 14 counters into 16-bit lanes (`0..5`: `nkr 6 0..5`, `6..7`: odd cyclic bip rank `4,5`,
`8..10`: even non-bip rank `3,4,5`, `11`: tri-free even non-bip, `12`: tri-free rank `≠ 5`,
`13`: even non-bip rank `< 3`). -/
def classify6 (m : ℕ) : ℕ :=
  let e := pop15 m
  if hasTri6 m then
    if e % 2 == 0 then
      let r := rank6 m
      if r == 3 then 1 <<< (16 * 8)
      else if r == 4 then 1 <<< (16 * 9)
      else if r == 5 then 1 <<< (16 * 10)
      else 1 <<< (16 * 13)
    else 0
  else
    let r := rank6 m
    if isBip6 m then
      let base := 1 <<< (16 * r)
      let oddCyc := if (e % 2 == 1) && (e != r) then
          if r == 4 then 1 <<< (16 * 6)
          else if r == 5 then 1 <<< (16 * 7)
          else 0
        else 0
      base + oddCyc
    else if e % 2 == 0 then
      let nb := if r == 3 then 1 <<< (16 * 8)
        else if r == 4 then 1 <<< (16 * 9)
        else if r == 5 then 1 <<< (16 * 10)
        else 1 <<< (16 * 13)
      nb + (1 <<< (16 * 11)) + (if r != 5 then 1 <<< (16 * 12) else 0)
    else 0

def sumTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | d + 1, s => sumTree f d s + sumTree f d (s + 2 ^ d)

private lemma sumTree_eq_sum_range (f : ℕ → ℕ) :
    ∀ (d s : ℕ), sumTree f d s = ∑ k ∈ Finset.range (2 ^ d), f (s + k)
  | 0, s => by simp [sumTree]
  | d + 1, s => by
    simp only [sumTree, sumTree_eq_sum_range f d, pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro k _; congr 1; omega

set_option maxHeartbeats 4000000 in
private lemma chunk_0  : sumTree classify6 11 (2048 * 0)  = 2299297223831418173869157620178583726603455915518263297 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_1  : sumTree classify6 11 (2048 * 1)  = 2874270967077253999177561278049129533945218785842626560 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_2  : sumTree classify6 11 (2048 * 2)  = 2299558833605723666320588047834567382452193634774220800 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_3  : sumTree classify6 11 (2048 * 3)  = 3449342629304842380050139192295949320700215760468836352 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_4  : sumTree classify6 11 (2048 * 4)  = 3640597657996494176650143919382546571221156692173586432 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_5  : sumTree classify6 11 (2048 * 5)  = 2108303804914071869720583320747970131931252703069470720 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_6  : sumTree classify6 11 (2048 * 6)  = 2683015938385602202577556550962532283424277854137876480 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_7  : sumTree classify6 11 (2048 * 7)  = 1342240181814163433500872696054836685060055760526901248 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_8  : sumTree classify6 11 (2048 * 8)  = 3640597657996494176650143919382546571221156692173586432 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_9  : sumTree classify6 11 (2048 * 9)  = 2108303804914071869720583320747970131931252703069470720 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_10 : sumTree classify6 11 (2048 * 10) = 2683015938385602202577556550962532283424277854137876480 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_11 : sumTree classify6 11 (2048 * 11) = 1342240181814163433500872696054836685060055760526901248 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_12 : sumTree classify6 11 (2048 * 12) = 3449231555737923521296178720629466406160495973010243584 := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_13 : sumTree classify6 11 (2048 * 13) = 576024564461842114782250526387902562323837641654534144  := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_14 : sumTree classify6 11 (2048 * 14) = 1312430990311781925277296173340410830812490586128384    := by decide
set_option maxHeartbeats 4000000 in
private lemma chunk_15 : sumTree classify6 11 (2048 * 15) = 1403042954484549675108014091549091352282972148465664    := by decide

private lemma sumTree_succ (f : ℕ → ℕ) (d s : ℕ) :
    sumTree f (d + 1) s = sumTree f d s + sumTree f d (s + 2 ^ d) := rfl

private lemma sumTree_15_split (f : ℕ → ℕ) :
    sumTree f 15 0 =
      (((sumTree f 11 (2048 * 0)  + sumTree f 11 (2048 * 1))  + (sumTree f 11 (2048 * 2)  + sumTree f 11 (2048 * 3))) +
       ((sumTree f 11 (2048 * 4)  + sumTree f 11 (2048 * 5))  + (sumTree f 11 (2048 * 6)  + sumTree f 11 (2048 * 7)))) +
      (((sumTree f 11 (2048 * 8)  + sumTree f 11 (2048 * 9))  + (sumTree f 11 (2048 * 10) + sumTree f 11 (2048 * 11))) +
       ((sumTree f 11 (2048 * 12) + sumTree f 11 (2048 * 13)) + (sumTree f 11 (2048 * 14) + sumTree f 11 (2048 * 15)))) := by
  have s1 : ∀ d s, sumTree f (d + 1) s = sumTree f d s + sumTree f d (s + 2 ^ d) := fun _ _ => rfl
  rw [s1 14 0, s1 13, s1 13, s1 12, s1 12, s1 12, s1 12,
      s1 11, s1 11, s1 11, s1 11, s1 11, s1 11, s1 11, s1 11]
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul]

private lemma sum_classify6_total :
    ∑ m ∈ Finset.range 32768, classify6 m =
      34498756414184463551994573669936259777641999193818988545 := by
  have h := sumTree_eq_sum_range classify6 15 0
  simp only [zero_add, show (2 ^ 15 : ℕ) = 32768 by norm_num] at h
  rw [← h, sumTree_15_split classify6,
      chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7,
      chunk_8, chunk_9, chunk_10, chunk_11, chunk_12, chunk_13, chunk_14, chunk_15]

/-- Slot predicate matching lane `j` of `classify6`. -/
def slotPred (j : Fin 14) (m : ℕ) : Prop :=
  match j.val with
  | 0  => isBip6 m = true ∧ rank6 m = 0
  | 1  => isBip6 m = true ∧ rank6 m = 1
  | 2  => isBip6 m = true ∧ rank6 m = 2
  | 3  => isBip6 m = true ∧ rank6 m = 3
  | 4  => isBip6 m = true ∧ rank6 m = 4
  | 5  => isBip6 m = true ∧ rank6 m = 5
  | 6  => isBip6 m = true ∧ pop15 m % 2 = 1 ∧ pop15 m ≠ rank6 m ∧ rank6 m = 4
  | 7  => isBip6 m = true ∧ pop15 m % 2 = 1 ∧ pop15 m ≠ rank6 m ∧ rank6 m = 5
  | 8  => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ rank6 m = 3
  | 9  => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ rank6 m = 4
  | 10 => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ rank6 m = 5
  | 11 => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ hasTri6 m = false
  | 12 => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ hasTri6 m = false ∧ rank6 m ≠ 5
  | _  => isBip6 m = false ∧ pop15 m % 2 = 0 ∧ rank6 m < 3

private lemma rank6_le_five (m : ℕ) : rank6 m ≤ 5 := by
  unfold rank6
  have h : ∀ (seen0 c1 c2 c3 c4 : ℕ),
      (if seen0 == 63 then 5 else
       let seen1 := if seen0 &&& 2 != 0 then seen0 else seen0 ||| c1
       let nc1 := if seen0 &&& 2 != 0 then 1 else 2
       if seen1 == 63 then 6 - nc1 else
       let seen2 := if seen1 &&& 4 != 0 then seen1 else seen1 ||| c2
       let nc2 := if seen1 &&& 4 != 0 then nc1 else nc1 + 1
       if seen2 == 63 then 6 - nc2 else
       let seen3 := if seen2 &&& 8 != 0 then seen2 else seen2 ||| c3
       let nc3 := if seen2 &&& 8 != 0 then nc2 else nc2 + 1
       if seen3 == 63 then 6 - nc3 else
       let seen4 := if seen3 &&& 16 != 0 then seen3 else seen3 ||| c4
       let nc4 := if seen3 &&& 16 != 0 then nc3 else nc3 + 1
       if seen4 == 63 then 6 - nc4 else
       6 - (nc4 + 1)) ≤ 5 := fun seen0 c1 c2 c3 c4 => by
    have h6 : ∀ n : ℕ, 1 ≤ n → 6 - n ≤ 5 := fun n hn => by omega
    by_cases e0 : (seen0 == 63) = true
    · simp only [e0, ↓reduceIte]; exact le_rfl
    · simp only [e0, ↓reduceIte]
      set seen1 := if seen0 &&& 2 != 0 then seen0 else seen0 ||| c1
      set nc1 := if seen0 &&& 2 != 0 then 1 else 2
      have hnc1 : 1 ≤ nc1 := by dsimp [nc1]; split_ifs <;> omega
      by_cases e1 : (seen1 == 63) = true
      · simp only [e1, ↓reduceIte]; exact h6 nc1 hnc1
      · simp only [e1, ↓reduceIte]
        set seen2 := if seen1 &&& 4 != 0 then seen1 else seen1 ||| c2
        set nc2 := if seen1 &&& 4 != 0 then nc1 else nc1 + 1
        have hnc2 : 1 ≤ nc2 := by dsimp [nc2]; split_ifs <;> omega
        by_cases e2 : (seen2 == 63) = true
        · simp only [e2, ↓reduceIte]; exact h6 nc2 hnc2
        · simp only [e2, ↓reduceIte]
          set seen3 := if seen2 &&& 8 != 0 then seen2 else seen2 ||| c3
          set nc3 := if seen2 &&& 8 != 0 then nc2 else nc2 + 1
          have hnc3 : 1 ≤ nc3 := by dsimp [nc3]; split_ifs <;> omega
          by_cases e3 : (seen3 == 63) = true
          · simp only [e3, ↓reduceIte]; exact h6 nc3 hnc3
          · simp only [e3, ↓reduceIte]
            set seen4 := if seen3 &&& 16 != 0 then seen3 else seen3 ||| c4
            set nc4 := if seen3 &&& 16 != 0 then nc3 else nc3 + 1
            have hnc4 : 1 ≤ nc4 := by dsimp [nc4]; split_ifs <;> omega
            by_cases e4 : (seen4 == 63) = true
            · simp only [e4, ↓reduceIte]; exact h6 nc4 hnc4
            · simp only [e4, ↓reduceIte]; exact h6 (nc4 + 1) (by omega)
  exact h _ _ _ _ _

private lemma classify6_eq_sum_slots {m : ℕ} (hm : m ∈ Finset.range 32768) :
    classify6 m = ∑ j : Fin 14, (if slotPred j m then 1 else 0) * 2 ^ (16 * j.val) := by
  have hlt : m < 32768 := Finset.mem_range.mp hm
  have hnotbip : hasTri6 m = true → isBip6 m = false := fun ht => by
    rw [Bool.eq_false_iff]; intro hb
    exact not_containsTriangle_of_isBipartite ((isBip6_iff hlt).mp hb) ((hasTri6_iff m).mp ht)
  have hr5 : rank6 m ≤ 5 := rank6_le_five m
  have he2 : pop15 m % 2 = 0 ∨ pop15 m % 2 = 1 := by omega
  have hsh : ∀ k : ℕ, (1 <<< k) = 2 ^ k := fun k => by rw [Nat.shiftLeft_eq, one_mul]
  let g (k : ℕ) : ℕ := if h : k < 14 then (if slotPred ⟨k, h⟩ m then 1 else 0) * 2 ^ (16 * k) else 0
  have hg_eq : (∑ j : Fin 14, (if slotPred j m then 1 else 0) * 2 ^ (16 * j.val)) = ∑ j : Fin 14, g j.val :=
    Finset.sum_congr rfl fun j _ => by simp [g, j.isLt]
  rw [hg_eq, Fin.sum_univ_eq_sum_range g]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, Nat.reduceLT, ↓reduceDIte, slotPred]
  unfold classify6; simp only [hsh]
  by_cases ht : hasTri6 m = true
  · have hb : isBip6 m = false := hnotbip ht
    simp only [ht, ↓reduceIte, hb, Bool.false_eq_true, false_and, zero_mul, add_zero, true_and,
      show (false = false) = True by simp]
    rcases he2 with he | he
    · simp only [he, beq_self_eq_true, ↓reduceIte, true_and]
      have : rank6 m = 0 ∨ rank6 m = 1 ∨ rank6 m = 2 ∨ rank6 m = 3 ∨ rank6 m = 4 ∨ rank6 m = 5 := by omega
      rcases this with hr | hr | hr | hr | hr | hr <;> simp [hr]
    · simp [he]
  · have htf : hasTri6 m = false := Bool.eq_false_iff.mpr ht
    simp only [htf, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hb : isBip6 m = true
    · simp only [hb, ↓reduceIte, Bool.true_eq_false, false_and, zero_mul, add_zero, true_and]
      have : rank6 m = 0 ∨ rank6 m = 1 ∨ rank6 m = 2 ∨ rank6 m = 3 ∨ rank6 m = 4 ∨ rank6 m = 5 := by omega
      rcases this with hr | hr | hr | hr | hr | hr <;>
        (rcases he2 with he | he <;>
          (by_cases hne : pop15 m = rank6 m <;> simp [hr, he, hne] <;> try ring))
    · have hbf : isBip6 m = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, false_and, zero_mul, add_zero, true_and]
      rcases he2 with he | he
      · simp only [he, beq_self_eq_true, ↓reduceIte, true_and]
        have : rank6 m = 0 ∨ rank6 m = 1 ∨ rank6 m = 2 ∨ rank6 m = 3 ∨ rank6 m = 4 ∨ rank6 m = 5 := by omega
        rcases this with hr | hr | hr | hr | hr | hr <;> simp [hr] <;> ring
      · simp [he]

private lemma base16_extract (f : Fin 14 → ℕ) (hbound : ∀ j, f j < 65536) (S : ℕ)
    (h : ∑ j : Fin 14, f j * 2 ^ (16 * j.val) = S) (j : Fin 14) :
    f j = (S / 2 ^ (16 * j.val)) % 65536 := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, 65535 * 2 ^ (16 * k) < 2 ^ (16 * n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, mul_one, pow_add]
      have : 2 ^ (16 * n) * 2 ^ 16 = 2 ^ (16 * n) + 65535 * 2 ^ (16 * n) := by norm_num; ring
      omega
  have hsplit : S =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 14 => i.val < j.val), f i * 2 ^ (16 * i.val)) +
      f j * 2 ^ (16 * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 14 => j.val < i.val), f i * 2 ^ (16 * i.val)) := by
    rw [← h]
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin 14 => i.val < j.val))
        (Finset.univ.filter (fun i : Fin 14 => j.val < i.val)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : Finset.univ = insert j
        (Finset.univ.filter (fun i : Fin 14 => i.val < j.val) ∪
         Finset.univ.filter (fun i : Fin 14 => j.val < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hjn : j ∉ (Finset.univ.filter (fun i : Fin 14 => i.val < j.val) ∪
        Finset.univ.filter (fun i : Fin 14 => j.val < i.val)) := by simp
    conv_lhs => rw [hu, Finset.sum_insert hjn, Finset.sum_union hdisj1]
    ring
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin 14 => i.val < j.val), f i * 2 ^ (16 * i.val)
  set hi := ∑ i ∈ Finset.univ.filter (fun i : Fin 14 => j.val < i.val), f i * 2 ^ (16 * i.val)
  have hlo : lo < 2 ^ (16 * j.val) := by
    calc lo ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 14 => i.val < j.val), 65535 * 2 ^ (16 * i.val) :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hbound i))
      _ = ∑ k ∈ Finset.range j.val, 65535 * 2 ^ (16 * k) := by
          refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk; have hkj := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_trans hkj j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
      _ < 2 ^ (16 * j.val) := hgeom j.val
  have hhi_dvd : 2 ^ (16 * j.val) * 65536 ∣ hi := by
    refine Finset.dvd_sum fun i hi => ?_
    have hlt := (Finset.mem_filter.mp hi).2
    have hpow : 2 ^ (16 * j.val) * 65536 ∣ 2 ^ (16 * i.val) := by
      rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_right hpow _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpos : 0 < 2 ^ (16 * j.val) := by positivity
  rw [hsplit, hq]
  have hdiv : (lo + f j * 2 ^ (16 * j.val) + 2 ^ (16 * j.val) * 65536 * q) / 2 ^ (16 * j.val)
      = f j + 65536 * q := by
    rw [show lo + f j * 2 ^ (16 * j.val) + 2 ^ (16 * j.val) * 65536 * q
          = lo + 2 ^ (16 * j.val) * (f j + 65536 * q) by ring,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hbound j)]

private lemma slot_card_eq (j : Fin 14) :
    ((Finset.range 32768).filter (slotPred j)).card =
      (34498756414184463551994573669936259777641999193818988545 / 2 ^ (16 * j.val)) % 65536 := by
  let f (i : Fin 14) : ℕ := ((Finset.range 32768).filter (slotPred i)).card
  have hbound : ∀ i : Fin 14, f i < 65536 := fun i =>
    lt_of_le_of_lt ((Finset.card_filter_le (Finset.range 32768) (slotPred i)).trans_eq (Finset.card_range 32768))
      (by norm_num)
  have hsum : ∑ i : Fin 14, f i * 2 ^ (16 * i.val) =
      34498756414184463551994573669936259777641999193818988545 := by
    rw [← sum_classify6_total, Finset.sum_congr rfl (fun m hm => classify6_eq_sum_slots hm),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  exact base16_extract f hbound _ hsum j

private lemma mem_bipartiteGraphs_6_iff (r : ℕ) (H : SimpleGraph (Fin 6)) :
    H ∈ bipartiteGraphs 6 r ↔ H.IsBipartite ∧ graphRank H = r := by
  unfold bipartiteGraphs; simp

private lemma nkr_6_eq_filter (r : ℕ) :
    nkr 6 r = ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = r)).card :=
  (card_bip_rank_subsets 6 r).symm

private lemma nb_even_rank_ge_three {T : Finset (Sym2 (Fin 6))} (hTs : T ⊆ allEdges 6)
    (hNB : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite) (hEv : Even T.card) :
    3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) := by
  by_contra hlt
  have hmem : T ∈ (allEdges 6).powerset.filter (fun S : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even S.card ∧
      graphRank (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))) < 3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTs, hNB, hEv, by omega⟩
  have hcard : ((allEdges 6).powerset.filter (fun S : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even S.card ∧
      graphRank (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))) < 3)).card = 0 := by
    rw [card_powerset_filter_eq_mask (Q := slotPred 13) (fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      simp only [slotPred, maskToEdges_card, rank6_eq_graphRank, Nat.even_iff]
      rw [← isBip6_iff hmlt, Bool.eq_false_iff])]
    have h0 := slot_card_eq 13; norm_num at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm; exact h0 (Finset.mem_range.mp hm)
  have hpos := Finset.card_pos.mpr ⟨T, hmem⟩; omega

end K6Exact

/-! ### Section 4: Exported `lem:six-counts` -/

/-- **Lemma `lem:six-counts` (Exact six-coordinate counts)**:
1. `eq:six-bip-counts`: `nkr 6 0..5 = (1, 15, 105, 480, 1545, 3031)`.
2. Odd-edge cyclic bipartite counts: `405` (rank 4) and `490` (rank 5).
3. Even-edge non-bipartite rank totals: `(255, 1546, 12047)` for ranks `3, 4, 5`.
4. Exact triangle-free even-edge non-bipartite count `360`, all of rank `5`. -/
theorem lem_six_counts :
    (nkr 6 0 = 1 ∧ nkr 6 1 = 15 ∧ nkr 6 2 = 105 ∧ nkr 6 3 = 480 ∧ nkr 6 4 = 1545 ∧ nkr 6 5 = 3031) ∧
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)).card = 405 ∧
     ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)).card = 490) ∧
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3)).card = 255 ∧
     ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)).card = 1546 ∧
     ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)).card = 12047) ∧
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
        ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
        Even T.card)).card = 360 ∧
     ∀ T ∈ (allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
        ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
        Even T.card),
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5) := by
  have hnkr : ∀ (r : Fin 6), nkr 6 r.val = ((Finset.range 32768).filter (K6Exact.slotPred ⟨r.val, by omega⟩)).card := by
    intro r
    rw [K6Exact.nkr_6_eq_filter]
    exact K6Exact.card_powerset_filter_eq_mask fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      fin_cases r <;> simp [K6Exact.slotPred, K6Exact.isBip6_iff hmlt, K6Exact.rank6_eq_graphRank]
  have hodd : ∀ (r : ℕ) (hr : r = 4 ∨ r = 5),
      ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = r)).card =
      ((Finset.range 32768).filter (K6Exact.slotPred (if r = 4 then 6 else 7))).card := by
    intro r hr
    exact K6Exact.card_powerset_filter_eq_mask fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      rcases hr with rfl | rfl <;>
        simp [K6Exact.slotPred, K6Exact.isBip6_iff hmlt, K6Exact.maskToEdges_card,
          K6Exact.isAcyclic_maskToEdges_iff, K6Exact.rank6_eq_graphRank, Nat.odd_iff]
  have hnb : ∀ (r : ℕ) (hr : r = 3 ∨ r = 4 ∨ r = 5),
      ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = r)).card =
      ((Finset.range 32768).filter (K6Exact.slotPred (if r = 3 then 8 else if r = 4 then 9 else 10))).card := by
    intro r hr
    exact K6Exact.card_powerset_filter_eq_mask fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      rcases hr with rfl | rfl | rfl <;>
        simp [K6Exact.slotPred, K6Exact.isBip6_iff hmlt, K6Exact.maskToEdges_card,
          K6Exact.rank6_eq_graphRank, Nat.even_iff, Bool.eq_false_iff]
  have htf_card : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
      Even T.card)).card = ((Finset.range 32768).filter (K6Exact.slotPred 11)).card :=
    K6Exact.card_powerset_filter_eq_mask fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      have htri : ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (K6Exact.maskToEdges m : Set (Sym2 (Fin 6)))) ↔
          K6Exact.hasTri6 m = false := by rw [← K6Exact.hasTri6_iff m]; simp
      simp only [K6Exact.slotPred, K6Exact.maskToEdges_card, Nat.even_iff]
      rw [← K6Exact.isBip6_iff hmlt, Bool.eq_false_iff, ← htri]
      exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨a, b, c⟩⟩
  have htf_bad : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
      Even T.card ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≠ 5)).card = 0 := by
    rw [K6Exact.card_powerset_filter_eq_mask (Q := K6Exact.slotPred 12) (fun m hm => by
      have hmlt := Finset.mem_range.mp hm
      have htri : ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (K6Exact.maskToEdges m : Set (Sym2 (Fin 6)))) ↔
          K6Exact.hasTri6 m = false := by rw [← K6Exact.hasTri6_iff m]; simp
      simp only [K6Exact.slotPred, K6Exact.maskToEdges_card, K6Exact.rank6_eq_graphRank, Nat.even_iff]
      rw [← K6Exact.isBip6_iff hmlt, Bool.eq_false_iff, ← htri]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨a, b, c, d⟩⟩)]
    have h0 := K6Exact.slot_card_eq 12; norm_num at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm; exact h0 (Finset.mem_range.mp hm)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := K6Exact.slot_card_eq 0;  rw [show (0 : ℕ) = (0 : Fin 6).val from rfl, hnkr 0]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 1;  rw [show (1 : ℕ) = (1 : Fin 6).val from rfl, hnkr 1]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 2;  rw [show (2 : ℕ) = (2 : Fin 6).val from rfl, hnkr 2]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 3;  rw [show (3 : ℕ) = (3 : Fin 6).val from rfl, hnkr 3]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 4;  rw [show (4 : ℕ) = (4 : Fin 6).val from rfl, hnkr 4]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 5;  rw [show (5 : ℕ) = (5 : Fin 6).val from rfl, hnkr 5]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 6;  rw [hodd 4 (Or.inl rfl)]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 7;  rw [hodd 5 (Or.inr rfl)]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 8;  rw [hnb 3 (Or.inl rfl)]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 9;  rw [hnb 4 (Or.inr (Or.inl rfl))]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 10; rw [hnb 5 (Or.inr (Or.inr rfl))]; exact h.trans (by norm_num)
  · have h := K6Exact.slot_card_eq 11; rw [htf_card]; exact h.trans (by norm_num)
  · intro T hT
    by_contra hne5
    have hf := Finset.mem_filter.mp hT
    have hm : T ∈ (allEdges 6).powerset.filter (fun S : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))).IsBipartite ∧
        ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))) ∧
        Even S.card ∧
        graphRank (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 6)))) ≠ 5) :=
      Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hne5⟩
    have hpos := Finset.card_pos.mpr ⟨T, hm⟩; omega

/-! ### Section 5: `lem:k6-estimates` (`eq:k6-closure` and `eq:k6-functional`) -/

/-- Exact closed form of `Jk 6 M` from `lem:six-counts` (`eq:k6-functional`). -/
theorem Jk_6_exact (M : ℝ) :
    Jk 6 M = 7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3 := by
  have hcnt := lem_six_counts.1
  have hA6 : (Acoef 6 : ℝ) = 15 := by norm_num [Acoef]
  have hcr2 : cr 2 = 1 / 2 := by unfold cr; norm_num
  have hcr3 : cr 3 = 2 := by unfold cr; norm_num
  have hcr4 : cr 4 = 13 / 2 := by unfold cr; norm_num
  have hcr5 : cr 5 = 20 := by unfold cr; norm_num
  unfold Jk
  rw [hA6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, pow_zero, pow_one, mul_one,
    Nat.cast_ofNat, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2.1, hcnt.2.2.2.2.2,
    hcr2, hcr3, hcr4, hcr5, zero_add]
  push_cast; ring

/-- **Lemma `lem:k6-estimates` (Six-coordinate bounds, `eq:k6-closure` and `eq:k6-functional`)**:
Exact closure and forest functional inequalities in six coordinates. -/
theorem lem_k6_estimates {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 6 γ) {M h : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin 6), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    (eventProb μ (GoodWord R) ≤ forestFunctional μ R
      - (1 - 255 * M - 1546 * M ^ 2 - 12047 * M ^ 3) * tau μ R
      - (1 - 1620 * M - 3400 * M ^ 2) * omega μ R) ∧
    (0 < h → h ≤ M →
      forestFunctional μ R ≤ bk 6 h + (bkPrime 6 h / 15) * totalDelta μ R h
        + (7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3) * totalVe μ R h) := by
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have hcnt := lem_six_counts
  have hclosure : eventProb μ (GoodWord R) ≤ forestFunctional μ R
      - (1 - 255 * M - 1546 * M ^ 2 - 12047 * M ^ 3) * tau μ R
      - (1 - 1620 * M - 3400 * M ^ 2) * omega μ R := by
    let NB := (allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card)
    let NB3 := NB.filter (fun T : Finset (Sym2 (Fin 6)) => graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3)
    let NB4 := NB.filter (fun T : Finset (Sym2 (Fin 6)) => graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)
    let NB5 := NB.filter (fun T : Finset (Sym2 (Fin 6)) => graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)
    have hNB_sum : nonBipEvenSum μ R ≤
        (255 * M + 1546 * M ^ 2 + 12047 * M ^ 3) * tau μ R + (1440 * M ^ 2) * omega μ R := by
      have hnb_eq : nonBipEvenSum μ R = ∑ T ∈ NB, eventProb μ (BadAll R T) := by
        unfold nonBipEvenSum; rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun T hT =>
          (eventProb_BadAll_eq_pGraph (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)).symm
      have hsub_r : NB = NB3 ∪ NB4 ∪ NB5 := by
        ext T; simp only [Finset.mem_union, NB3, NB4, NB5, NB, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTs, hNB, hEv⟩
          have hge3 := K6Exact.nb_even_rank_ge_three hTs hNB hEv
          have hle5 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≤ 5 := by
            obtain ⟨m, _, rfl⟩ := K6Exact.maskToEdges_surj T hTs
            rw [← K6Exact.rank6_eq_graphRank]
            exact K6Exact.rank6_le_five m
          rcases (by omega : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3 ∨
                              graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4 ∨
                              graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5) with h3 | h4 | h5
          · exact Or.inl (Or.inl ⟨⟨hTs, hNB, hEv⟩, h3⟩)
          · exact Or.inl (Or.inr ⟨⟨hTs, hNB, hEv⟩, h4⟩)
          · exact Or.inr ⟨⟨hTs, hNB, hEv⟩, h5⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hpt : ∀ T ∈ NB, eventProb μ (BadAll R T) ≤
          (M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2) * tau μ R) +
          (if ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) then 4 * M ^ 2 * omega μ R else 0) := by
        intro T hT
        have hf := Finset.mem_filter.mp hT; have hTs := Finset.mem_powerset.mp hf.1
        rw [eventProb_BadAll_eq_pGraph hTs]
        by_cases htri : ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        · rw [if_neg (not_not.mpr htri), add_zero]
          have hb := odd_reduction_of_containsTriangle hμ hM0 hM htri
          have hr3 := K6Exact.nb_even_rank_ge_three hTs hf.2.1 hf.2.2
          rwa [show graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) + 1 - 3 =
              graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2 by omega] at hb
        · rw [if_pos htri]
          have hb := odd_reduction_triangleFree hμ hM0 hM hf.2.1 htri
          have hr5 := hcnt.2.2.2.2 T (Finset.mem_filter.mpr ⟨hf.1, hf.2.1, htri, hf.2.2⟩)
          rw [hr5] at hb ⊢; simpa [mul_assoc, mul_left_comm, mul_comm] using hb
      rw [hnb_eq]
      calc ∑ T ∈ NB, eventProb μ (BadAll R T)
          ≤ ∑ T ∈ NB, (M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2) * tau μ R)
            + ∑ T ∈ NB, (if ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) then 4 * M ^ 2 * omega μ R else 0) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
        _ = (255 * M + 1546 * M ^ 2 + 12047 * M ^ 3) * tau μ R + (1440 * M ^ 2) * omega μ R := by
            congr 1
            · rw [hsub_r, Finset.sum_union, Finset.sum_union]
              · have s3 : ∑ T ∈ NB3, M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2) * tau μ R = 255 * M * tau μ R := by
                  rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const, nsmul_eq_mul]
                  have hc : NB3.card = 255 := by convert hcnt.2.2.1.1 using 2; ext T; simp [NB3, NB, and_assoc]
                  rw [hc]; push_cast; ring
                have s4 : ∑ T ∈ NB4, M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2) * tau μ R = 1546 * M ^ 2 * tau μ R := by
                  rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const, nsmul_eq_mul]
                  have hc : NB4.card = 1546 := by convert hcnt.2.2.1.2.1 using 2; ext T; simp [NB4, NB, and_assoc]
                  rw [hc]; push_cast; ring
                have s5 : ∑ T ∈ NB5, M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) - 2) * tau μ R = 12047 * M ^ 3 * tau μ R := by
                  rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const, nsmul_eq_mul]
                  have hc : NB5.card = 12047 := by convert hcnt.2.2.1.2.2 using 2; ext T; simp [NB5, NB, and_assoc]
                  rw [hc]; push_cast; ring
                rw [s3, s4, s5]; ring
              · exact Finset.disjoint_left.mpr fun T h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
              · exact Finset.disjoint_left.mpr fun T h1 h2 => by
                  have h5 := (Finset.mem_filter.mp h2).2
                  rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hc : (NB.filter (fun T : Finset (Sym2 (Fin 6)) => ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))).card = 360 := by
                refine Eq.trans ?_ hcnt.2.2.2.1
                congr 1; ext T; simp only [NB, Finset.mem_filter]
                exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
              rw [hc]; push_cast; ring
    have hodd_sum : bipDefectOddSum μ R ≤ (1620 * M + 1960 * M ^ 2) * omega μ R := by
      let OB := (allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic)
      let OB4 := OB.filter (fun T : Finset (Sym2 (Fin 6)) => graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)
      let OB5 := OB.filter (fun T : Finset (Sym2 (Fin 6)) => graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)
      have hOB_eq : bipDefectOddSum μ R = ∑ T ∈ OB,
          (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) -
           pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))) := by
        unfold bipDefectOddSum; rw [← Finset.sum_filter]; symm
        apply Finset.sum_subset
        · intro T hT; have h := Finset.mem_filter.mp hT; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩
        · intro T hT hnot; have h := Finset.mem_filter.mp hT
          have hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic := by
            by_contra hna; exact hnot (Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2, hna⟩)
          rw [pbar_of_acyclic R hA]; ring
      have hpart : OB = OB4 ∪ OB5 := by
        ext T; simp only [Finset.mem_union, OB4, OB5, OB, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTs, hB, hOdd, hNA⟩
          have hOddG : Odd (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).edgeSet.ncard := by
            rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTs]; exact hOdd
          have h4 := four_le_graphRank_of_isBipartite_of_odd_card_of_not_isAcyclic hB hOddG hNA
          have h5 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≤ 5 := by
            obtain ⟨m, _, rfl⟩ := K6Exact.maskToEdges_surj T hTs
            rw [← K6Exact.rank6_eq_graphRank]
            exact K6Exact.rank6_le_five m
          rcases (by omega : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4 ∨
                              graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5) with r4 | r5
          · exact Or.inl ⟨⟨hTs, hB, hOdd, hNA⟩, r4⟩
          · exact Or.inr ⟨⟨hTs, hB, hOdd, hNA⟩, r5⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      rw [hOB_eq, hpart, Finset.sum_union (Finset.disjoint_left.mpr fun T h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
      have h4 : ∑ T ∈ OB4, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) -
          pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))) ≤ 1620 * M * omega μ R := by
        have hpt : ∀ T ∈ OB4, pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) -
            pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≤ 4 * M * omega μ R := fun T hT => by
          have hb := (bip_completion hμ (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2.1 hM0 hM).2
          rw [(Finset.mem_filter.mp hT).2] at hb; simpa [mul_assoc, mul_left_comm, mul_comm] using hb
        have hc : OB4.card = 405 := by convert hcnt.2.1.1 using 2; ext T; simp [OB4, OB, and_assoc]
        calc _ ≤ ∑ _T ∈ OB4, (4 * M * omega μ R) := Finset.sum_le_sum hpt
          _ = 1620 * M * omega μ R := by rw [Finset.sum_const, nsmul_eq_mul, hc]; push_cast; ring
      have h5 : ∑ T ∈ OB5, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) -
          pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))) ≤ 1960 * M ^ 2 * omega μ R := by
        have hpt : ∀ T ∈ OB5, pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) -
            pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≤ 4 * M ^ 2 * omega μ R := fun T hT => by
          have hb := (bip_completion hμ (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2.1 hM0 hM).2
          rw [(Finset.mem_filter.mp hT).2] at hb; simpa [mul_assoc, mul_left_comm, mul_comm] using hb
        have hc : OB5.card = 490 := by convert hcnt.2.1.2 using 2; ext T; simp [OB5, OB, and_assoc]
        calc _ ≤ ∑ _T ∈ OB5, (4 * M ^ 2 * omega μ R) := Finset.sum_le_sum hpt
          _ = 1960 * M ^ 2 * omega μ R := by rw [Finset.sum_const, nsmul_eq_mul, hc]; push_cast; ring
      linarith
    have hdec := closure_decomposition μ R
    have hnb_s := nonBipSum_le_evenPart_sub_tau hμ R
    have hbd_eq := bipDefectSum_eq_even_sub_odd μ R
    have hfour := omega_le_bipDefectEvenSum hμ R
    linarith
  refine ⟨hclosure, fun hh0 hhM => ?_⟩
  have hmain := hmain_of_polynomial (k := 6) (μ := μ) (by omega) R h hh0 (fun x hx => bk_eq_bipPolynomial_of_pos hx)
  have herr := herror_bound (k := 6) (μ := μ) (by omega) R M h
  have hfexp := functional_expansion_of_sum_identities hμ R hM0 hh0.le (hhM.trans hM1) hhM hM hmain herr
  have hA6 : (Acoef 6 : ℝ) = 15 := by norm_num [Acoef]
  rw [hA6, Jk_6_exact M] at hfexp
  linarith [(abs_le.mp hfexp).2]

/-! ### Section 6: Exact `k = 6` penalty polynomial `Lambda6` and `q ≥ 150000` bound -/

/-- Exact rational penalty polynomial `Λ(h)` from Appendix A.3 of the paper. -/
def Lambda6 (h : ℝ) : ℝ :=
  55454 * h + 136857600 * h ^ 2 + 171799056196 * h ^ 3 + 116666827200000 * h ^ 4

/-- Direct rational evaluation confirming `Λ(1 / 150000) < 2 / 5`. -/
theorem Lambda6_150000_lt : Lambda6 (1 / 150000) < 2 / 5 := by
  unfold Lambda6; norm_num

/-- **Appendix A.3 exact penalty bound (`k = 6, q ≥ 150000`)**:
If `150000 ≤ q` and `h = q⁻¹ ≤ M ≤ 90 * h`, then
`eventProb μ (GoodWord R) ≤ Bk 6 q - (3 / 5) * totalDelta μ R h`. -/
theorem k6_penalty_exact {q : ℕ} (hq : 150000 ≤ q)
    {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 6 γ)
    (hloop : AuxLoopless (by omega : 0 < 6) R)
    (hTfree : AuxTFree (by omega : 0 < 6) R (q + 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hhM : (q : ℝ)⁻¹ ≤ M) (hM90 : M ≤ 90 * (q : ℝ)⁻¹)
    (hM : ∀ (i j v : Fin 6), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R) ≤ Bk 6 q - (3 / 5) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq150k : (150000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh150k : h ≤ 1 / 150000 := by
    dsimp [h]; rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 150000)]; norm_num; linarith
  have hM_le : M ≤ 3 / 5000 := by linarith
  have hM1 : M ≤ 1 := by linarith
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have ht0 : 0 ≤ totalDelta μ R h := by
    have ha0 := layerA0_nonneg (k := 6) (by omega) (by omega) hqpos hμ R hloop hTfree hM0 hM rfl
    have hle := layerA0_le_two_mul_layerT (k := 6) (by omega) (by omega) hqpos hμ R hloop hTfree rfl
    rw [layerT_eq_totalDelta (by omega : 0 < 6) μ R h] at hle; linarith
  have hV88 : totalVe μ R h ≤ 88 * M * totalDelta μ R h := by
    have hv := variance_bound_totalVe (k := 6) (by omega) hqpos hμ R hloop hTfree hM0 hM
    have hck6 : ck 6 = 88 := by norm_num [ck]
    rwa [hck6] at hv
  obtain ⟨hcl, hfn⟩ := lem_k6_estimates hμ R hM0 hM1 hM
  have hfn' := hfn hh0 hhM
  have hc_tau : 0 ≤ 1 - 255 * M - 1546 * M ^ 2 - 12047 * M ^ 3 := by
    have hsq : M ^ 2 ≤ (3 / 5000 : ℝ) ^ 2 := by nlinarith only [hM0, hM_le]
    have hcu : M ^ 3 ≤ (3 / 5000 : ℝ) ^ 3 := by nlinarith only [hM0, hM_le, hsq]
    linarith
  have hc_om : 0 ≤ 1 - 1620 * M - 3400 * M ^ 2 := by
    have hsq : M ^ 2 ≤ (3 / 5000 : ℝ) ^ 2 := by nlinarith only [hM0, hM_le]
    linarith
  have hJk_nn : 0 ≤ 7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3 := by positivity
  have hJk_mono : 7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3
      ≤ 7 + 192 * (90 * h) + 2678 * (90 * h) ^ 2 + (60620 / 3 : ℝ) * (90 * h) ^ 3 := by
    have hsq : M ^ 2 ≤ (90 * h) ^ 2 := by nlinarith only [hM0, hM90]
    have hcu : M ^ 3 ≤ (90 * h) ^ 3 := by nlinarith only [hM0, hM90, hsq]
    linarith
  have hV_bd : (7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3) * totalVe μ R h
      ≤ (7 + 192 * (90 * h) + 2678 * (90 * h) ^ 2 + (60620 / 3 : ℝ) * (90 * h) ^ 3) * (88 * (90 * h) * totalDelta μ R h) := by
    calc _ ≤ (7 + 192 * M + 2678 * M ^ 2 + (60620 / 3 : ℝ) * M ^ 3) * (88 * M * totalDelta μ R h) :=
          mul_le_mul_of_nonneg_left hV88 hJk_nn
      _ ≤ (7 + 192 * (90 * h) + 2678 * (90 * h) ^ 2 + (60620 / 3 : ℝ) * (90 * h) ^ 3) * (88 * (90 * h) * totalDelta μ R h) :=
          mul_le_mul hJk_mono (mul_le_mul_of_nonneg_right (by linarith) ht0) (by positivity) (by positivity)
  have hLam_mono : Lambda6 h ≤ Lambda6 (1 / 150000) := by
    unfold Lambda6
    have hsq : h ^ 2 ≤ (1 / 150000 : ℝ) ^ 2 := by nlinarith only [hh0, hh150k]
    have hcu : h ^ 3 ≤ (1 / 150000 : ℝ) ^ 3 := by nlinarith only [hh0, hh150k, hsq]
    have hq4 : h ^ 4 ≤ (1 / 150000 : ℝ) ^ 4 := by nlinarith only [hh0, hh150k, hcu]
    linarith
  have hcoeff : bkPrime 6 h / 15
      + (7 + 192 * (90 * h) + 2678 * (90 * h) ^ 2 + (60620 / 3 : ℝ) * (90 * h) ^ 3) * (88 * (90 * h))
      ≤ -1 + Lambda6 h := by
    rw [bkPrime_six_eq h hh0]; unfold Lambda6
    have hpos : 0 ≤ 78 * h ^ 2 + (541 / 3 : ℝ) * h ^ 4 := by positivity
    linarith
  have hfinal : (bkPrime 6 h / 15
      + (7 + 192 * (90 * h) + 2678 * (90 * h) ^ 2 + (60620 / 3 : ℝ) * (90 * h) ^ 3) * (88 * (90 * h)))
      * totalDelta μ R h ≤ -(3 / 5 : ℝ) * totalDelta μ R h :=
    mul_le_mul_of_nonneg_right (by linarith [Lambda6_150000_lt]) ht0
  have hBk6 : Bk 6 q = bk 6 h := rfl
  have hdrop1 := mul_nonneg hc_tau htau0
  have hdrop2 := mul_nonneg hc_om homega0
  linarith

end UniformTuran
