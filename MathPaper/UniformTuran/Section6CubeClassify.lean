import MathPaper.UniformTuran.Section6Cube

namespace UniformTuran

open Finset

abbrev Cube3 := Fin 2 × Fin 2 × Fin 2

def bitFlip (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

def antipode (v : Cube3) : Cube3 :=
  (bitFlip v.1, bitFlip v.2.1, bitFlip v.2.2)

def IsTransversal (T : Finset Cube3) : Prop :=
  T.card = 4 ∧ ∀ v : Cube3, v ∈ T → antipode v ∉ T

def IsFace (T : Finset Cube3) : Prop :=
  (∀ v, v ∈ T ↔ v.1 = 0) ∨ (∀ v, v ∈ T ↔ v.1 = 1) ∨
  (∀ v, v ∈ T ↔ v.2.1 = 0) ∨ (∀ v, v ∈ T ↔ v.2.1 = 1) ∨
  (∀ v, v ∈ T ↔ v.2.2 = 0) ∨ (∀ v, v ∈ T ↔ v.2.2 = 1)

def IsStar (T : Finset Cube3) : Prop :=
  ∃ c : Cube3, ∀ v : Cube3, v ∈ T ↔
    (v = c ∨ (v.1 = c.1 ∧ v.2.1 = c.2.1 ∧ v.2.2 ≠ c.2.2) ∨
      (v.1 = c.1 ∧ v.2.1 ≠ c.2.1 ∧ v.2.2 = c.2.2) ∨
      (v.1 ≠ c.1 ∧ v.2.1 = c.2.1 ∧ v.2.2 = c.2.2))

def IsParity (T : Finset Cube3) : Prop :=
  (∀ v, v ∈ T ↔ (v.1.val + v.2.1.val + v.2.2.val) % 2 = 0) ∨
  (∀ v, v ∈ T ↔ (v.1.val + v.2.1.val + v.2.2.val) % 2 = 1)

def hdist (v w : Cube3) : ℕ :=
  (if v.1 = w.1 then 0 else 1) + (if v.2.1 = w.2.1 then 0 else 1)
    + (if v.2.2 = w.2.2 then 0 else 1)

lemma hdist_antipode (v : Cube3) : hdist v (antipode v) = 3 := by
  rcases v with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [hdist, antipode, bitFlip]

lemma hdist_le_three (v w : Cube3) : hdist v w ≤ 3 := by
  unfold hdist
  split_ifs <;> omega

lemma hdist_eq_one_iff (v w : Cube3) :
    hdist v w = 1 ↔
      (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2) ∨
      (v.1 = w.1 ∧ v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2) ∨
      (v.1 ≠ w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2 = w.2.2) := by
  unfold hdist
  by_cases h1 : v.1 = w.1 <;> by_cases h2 : v.2.1 = w.2.1 <;>
    by_cases h3 : v.2.2 = w.2.2 <;> simp [h1, h2, h3]

def bitSum (v : Cube3) : ℕ := v.1.val + v.2.1.val + v.2.2.val

lemma hdist_eq_three_iff (v w : Cube3) : hdist v w = 3 ↔ w = antipode v := by
  rcases v with ⟨a, b, c⟩
  rcases w with ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [hdist, antipode, bitFlip]

lemma hdist_parity (v w : Cube3) :
    hdist v w % 2 = (bitSum v + bitSum w) % 2 := by
  rcases v with ⟨a, b, c⟩
  rcases w with ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [hdist, bitSum]

lemma hdist_eq_zero_iff (v w : Cube3) : hdist v w = 0 ↔ v = w := by
  rcases v with ⟨a, b, c⟩
  rcases w with ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [hdist]

lemma hdist_comm (v w : Cube3) : hdist v w = hdist w v := by
  rcases v with ⟨a, b, c⟩
  rcases w with ⟨a', b', c'⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [hdist]

lemma neighbor_count_three (v : Cube3) :
    ((Finset.univ : Finset Cube3).filter (fun w => hdist v w = 1)).card = 3 := by
  rcases v with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma isStar_of_neighbor_count_three (T : Finset Cube3) (hT : IsTransversal T)
    {v : Cube3} (hv : v ∈ T)
    (hcount : (T.filter (fun w => hdist v w = 1)).card = 3) :
    IsStar T := by
  classical
  let N : Finset Cube3 := T.filter (fun w => hdist v w = 1)
  have hvv : hdist v v = 0 := by unfold hdist; simp
  have hvN : v ∉ N := by
    simp [N, hvv]
  have hNsub : N ⊆ T.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    have hw' := hw
    dsimp [N] at hw'
    rw [Finset.mem_filter] at hw'
    have hwT : w ∈ T := hw'.1
    have hdw : hdist v w = 1 := hw'.2
    constructor
    · intro hwv
      subst hwv
      simp [hdist] at hdw
    · exact hwT
  have hcardErase : (T.erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hv, hT.1]
  have hNeq : N = T.erase v := by
    apply Finset.eq_of_subset_of_card_le hNsub
    rw [show N.card = 3 from hcount, hcardErase]
  let AllN : Finset Cube3 :=
    (Finset.univ : Finset Cube3).filter (fun w => hdist v w = 1)
  have hAllsub : N ⊆ AllN := by
    intro w hw
    have hw' := hw
    dsimp [N] at hw'
    rw [Finset.mem_filter] at hw'
    simp [AllN, hw'.1, hw'.2]
  have hAllNeq : N = AllN := by
    apply Finset.eq_of_subset_of_card_le hAllsub
    rw [show N.card = 3 from hcount, neighbor_count_three v]
  refine ⟨v, ?_⟩
  intro u
  by_cases huv : u = v
  · subst u
    simp [hv]
  · constructor
    · intro huT
      have hmem : u ∈ T.erase v := Finset.mem_erase.mpr ⟨huv, huT⟩
      have huN : u ∈ N := by rwa [hNeq]
      have huN' := huN
      dsimp [N] at huN'
      rw [Finset.mem_filter] at huN'
      have hd : hdist v u = 1 := huN'.2
      have hd' : hdist u v = 1 := by rwa [hdist_comm]
      have hnb := (hdist_eq_one_iff u v).mp hd'
      simpa [huv] using hnb
    · intro hnb
      rcases hnb with heq | hnei
      · exact (huv heq).elim
      · have hd : hdist u v = 1 := (hdist_eq_one_iff u v).mpr hnei
        have hd' : hdist v u = 1 := by rwa [hdist_comm]
        have huAll : u ∈ AllN := by simp [AllN, hd']
        have huN : u ∈ N := by rwa [hAllNeq]
        have hmem : u ∈ T.erase v := by rwa [← hNeq]
        exact (Finset.mem_erase.mp hmem).2

lemma bitFlip_involutive (x : Fin 2) : bitFlip (bitFlip x) = x := by
  fin_cases x <;> simp [bitFlip]

lemma antipode_involutive (v : Cube3) : antipode (antipode v) = v := by
  rcases v with ⟨a, b, c⟩
  simp [antipode, bitFlip_involutive]

lemma antipode_injective : Function.Injective (antipode : Cube3 → Cube3) := by
  intro x y h
  have := congrArg antipode h
  simpa [antipode_involutive] using this

lemma IsTransversal.antipode_mem_of_not_mem {T : Finset Cube3} (hT : IsTransversal T)
    {u : Cube3} (hu : u ∉ T) : antipode u ∈ T := by
  classical
  let A : Finset Cube3 := T.image antipode
  have hAcard : A.card = 4 := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ antipode_injective, hT.1]
  have hdisj : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    rw [Finset.mem_image] at hxA
    rcases hxA with ⟨y, hyT, hyx⟩
    exact hT.2 y hyT (by rw [hyx]; exact hx)
  have hunion_card : (T ∪ A).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hT.1, hAcard]
  have huniv_card : (Finset.univ : Finset Cube3).card = 8 := by
    simp [Cube3]
  have hsub : T ∪ A ⊆ (Finset.univ : Finset Cube3) := Finset.subset_univ _
  have hEq : T ∪ A = (Finset.univ : Finset Cube3) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hunion_card, huniv_card]
  have hu_union : u ∈ T ∪ A := by rw [hEq]; simp
  rcases Finset.mem_union.mp hu_union with huT | huA
  · exact (hu huT).elim
  · rw [Finset.mem_image] at huA
    rcases huA with ⟨y, hyT, hyu⟩
    have hAu : antipode u = y := by
      rw [← hyu, antipode_involutive]
    rw [hAu]
    exact hyT

lemma bitSum_le_three (v : Cube3) : bitSum v ≤ 3 := by
  rcases v with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [bitSum]

lemma mod2_eq_of_add_mod2_zero {a b : ℕ} :
    (a + b) % 2 = 0 ↔ a % 2 = b % 2 := by
  have h := Nat.add_mod a b 2
  have ha := Nat.mod_lt a (by norm_num : 0 < 2)
  have hb := Nat.mod_lt b (by norm_num : 0 < 2)
  omega

lemma mod2_three_sub_ne (s : ℕ) (hs : s ≤ 3) : (3 - s) % 2 ≠ s % 2 := by
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;> norm_num

lemma bitSum_antipode (v : Cube3) : bitSum (antipode v) = 3 - bitSum v := by
  rcases v with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [bitSum, antipode, bitFlip]

lemma isParity_of_neighbor_count_zero (T : Finset Cube3) (hT : IsTransversal T)
    {v : Cube3} (hv : v ∈ T)
    (hcount : (T.filter (fun w => hdist v w = 1)).card = 0) :
    IsParity T := by
  classical
  have hno1 : ∀ w ∈ T, w ≠ v → hdist v w ≠ 1 := by
    intro w hw hwv hd1
    have hmem : w ∈ T.filter (fun w => hdist v w = 1) := Finset.mem_filter.mpr ⟨hw, hd1⟩
    have hpos : 0 < (T.filter (fun w => hdist v w = 1)).card := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hd2 : ∀ w ∈ T, w ≠ v → hdist v w = 2 := by
    intro w hw hwv
    have hne1 := hno1 w hw hwv
    have hle := hdist_le_three v w
    have hne0 : hdist v w ≠ 0 := by
      intro h0
      exact hwv ((hdist_eq_zero_iff v w).mp h0).symm
    have hne3 : hdist v w ≠ 3 := by
      intro h3
      have hWa : w = antipode v := (hdist_eq_three_iff v w).mp h3
      rw [hWa] at hw
      exact hT.2 v hv hw
    omega
  have hforward : ∀ w ∈ T, bitSum w % 2 = bitSum v % 2 := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
    · have h2 := hd2 w hw hwv
      have hpar := hdist_parity v w
      rw [h2] at hpar
      have hsum0 : (bitSum v + bitSum w) % 2 = 0 := by omega
      have hsum0' : (bitSum w + bitSum v) % 2 = 0 := by
        simpa [Nat.add_comm] using hsum0
      exact mod2_eq_of_add_mod2_zero.mp hsum0'
  have hvpar : bitSum v % 2 = 0 ∨ bitSum v % 2 = 1 := by omega
  rcases hvpar with hp | hp
  · left
    intro u
    constructor
    · intro hu
      exact (hforward u hu).trans hp
    · intro hbu
      by_contra hu
      have hAu : antipode u ∈ T := hT.antipode_mem_of_not_mem hu
      have hparA := hforward (antipode u) hAu
      have hbit := bitSum_antipode u
      rw [hbit] at hparA
      have hbu' : bitSum u % 2 = 0 := by simpa [bitSum] using hbu
      have hEq : (3 - bitSum u) % 2 = bitSum u % 2 := by
        rw [hparA, hp, hbu']
      exact (mod2_three_sub_ne (bitSum u) (bitSum_le_three u)) hEq
  · right
    intro u
    constructor
    · intro hu
      exact (hforward u hu).trans hp
    · intro hbu
      by_contra hu
      have hAu : antipode u ∈ T := hT.antipode_mem_of_not_mem hu
      have hparA := hforward (antipode u) hAu
      have hbit := bitSum_antipode u
      rw [hbit] at hparA
      have hbu' : bitSum u % 2 = 1 := by simpa [bitSum] using hbu
      have hEq : (3 - bitSum u) % 2 = bitSum u % 2 := by
        rw [hparA, hp, hbu']
      exact (mod2_three_sub_ne (bitSum u) (bitSum_le_three u)) hEq

lemma hdist_neighbor_dist_two (v u w : Cube3)
    (hvu : hdist v u = 1) (hvw : hdist v w = 2) :
    hdist u w = 1 ∨ w = antipode u := by
  rcases v with ⟨a, b, c⟩
  rcases u with ⟨a', b', c'⟩
  rcases w with ⟨a'', b'', c''⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    fin_cases a'' <;> fin_cases b'' <;> fin_cases c'' <;>
    simp [hdist, antipode, bitFlip] at hvu hvw ⊢ <;> omega

lemma isStar_of_neighbor_count_one (T : Finset Cube3) (hT : IsTransversal T)
    {v : Cube3} (hv : v ∈ T)
    (hcount : (T.filter (fun w => hdist v w = 1)).card = 1) :
    IsStar T := by
  classical
  rcases Finset.card_eq_one.mp hcount with ⟨u, huEq⟩
  have huF : u ∈ T.filter (fun w => hdist v w = 1) := by rw [huEq]; simp
  have huT : u ∈ T := (Finset.mem_filter.mp huF).1
  have hvu : hdist v u = 1 := (Finset.mem_filter.mp huF).2
  have hvu' : hdist u v = 1 := by rwa [hdist_comm]
  let Nu : Finset Cube3 := T.filter (fun w => hdist u w = 1)
  have hsub : T.erase u ⊆ Nu := by
    intro w hw
    have hwT : w ∈ T := (Finset.mem_erase.mp hw).2
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    by_cases hwv : w = v
    · subst w
      exact Finset.mem_filter.mpr ⟨hv, hvu'⟩
    have hdv1 : hdist v w ≠ 1 := by
      intro hd1
      have hwF : w ∈ T.filter (fun w => hdist v w = 1) :=
        Finset.mem_filter.mpr ⟨hwT, hd1⟩
      rw [huEq] at hwF
      simp at hwF
      exact hwu hwF
    have hdv0 : hdist v w ≠ 0 := by
      intro h0
      exact hwv ((hdist_eq_zero_iff v w).mp h0).symm
    have hdv3 : hdist v w ≠ 3 := by
      intro h3
      have hWa : w = antipode v := (hdist_eq_three_iff v w).mp h3
      exact hT.2 v hv (by simpa [hWa] using hwT)
    have hdv2 : hdist v w = 2 := by
      have := hdist_le_three v w
      omega
    have hgeom := hdist_neighbor_dist_two v u w hvu hdv2
    rcases hgeom with h1 | hanti
    · exact Finset.mem_filter.mpr ⟨hwT, h1⟩
    · exfalso
      exact hT.2 u huT (by simpa [hanti] using hwT)
  have hsub2 : Nu ⊆ T.erase u := by
    intro w hw
    have hwT : w ∈ T := (Finset.mem_filter.mp hw).1
    have hdu : hdist u w = 1 := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := by
      intro hwu; subst w; simp [hdist] at hdu
    exact Finset.mem_erase.mpr ⟨hwu, hwT⟩
  have hNuEq : Nu = T.erase u := by
    apply Finset.eq_of_subset_of_card_le hsub2 (Finset.card_le_card hsub)
  have hcardNu : Nu.card = 3 := by
    rw [hNuEq, Finset.card_erase_of_mem huT, hT.1]
  exact isStar_of_neighbor_count_three T hT huT hcardNu

lemma hdist_two_of_two_neighbors (v u w : Cube3)
    (hvu : hdist v u = 1) (hvw : hdist v w = 1) (huw : u ≠ w) :
    hdist u w = 2 := by
  rcases v with ⟨a, b, c⟩
  rcases u with ⟨a', b', c'⟩
  rcases w with ⟨a'', b'', c''⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    fin_cases a'' <;> fin_cases b'' <;> fin_cases c'' <;>
    simp [hdist] at hvu hvw huw ⊢ <;> omega

set_option maxHeartbeats 8000000 in
lemma isFace_of_two_neighbors_geometry (v u w r : Cube3)
    (hvu : hdist v u = 1) (hvw : hdist v w = 1) (huw : u ≠ w)
    (hvr : hdist v r = 2)
    (hru : hdist u r = 1) (hrw : hdist w r = 1) :
    IsFace ({v, u, w, r} : Finset Cube3) := by
  rcases v with ⟨a, b, c⟩
  rcases u with ⟨a', b', c'⟩
  rcases w with ⟨a'', b'', c''⟩
  rcases r with ⟨ra, rb, rc⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    fin_cases a'' <;> fin_cases b'' <;> fin_cases c'' <;>
    fin_cases ra <;> fin_cases rb <;> fin_cases rc <;>
    simp [hdist] at hvu hvw huw hvr hru hrw ⊢ <;>
    simp_all [IsFace]

lemma isFace_of_neighbor_count_two (T : Finset Cube3) (hT : IsTransversal T)
    {v : Cube3} (hv : v ∈ T)
    (hcount : (T.filter (fun w => hdist v w = 1)).card = 2) :
    IsFace T := by
  classical
  rcases Finset.card_eq_two.mp hcount with ⟨u, w, huw, hfilter⟩
  have huF : u ∈ T.filter (fun w => hdist v w = 1) := by rw [hfilter]; simp
  have hwF : w ∈ T.filter (fun w => hdist v w = 1) := by rw [hfilter]; simp
  have huT : u ∈ T := (Finset.mem_filter.mp huF).1
  have hwT : w ∈ T := (Finset.mem_filter.mp hwF).1
  have hvu : hdist v u = 1 := (Finset.mem_filter.mp huF).2
  have hvw : hdist v w = 1 := (Finset.mem_filter.mp hwF).2
  have hvue : v ≠ u := by
    intro h; rw [h] at hvu; simp [hdist] at hvu
  have hvwe : v ≠ w := by
    intro h; rw [h] at hvw; simp [hdist] at hvw
  let S : Finset Cube3 := {v, u, w}
  have hScard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hvue, hvwe]), Finset.card_pair huw]
  have hrex : ∃ r : Cube3, r ∈ T ∧ r ∉ S := by
    by_contra hno
    have hsub : T ⊆ S := by
      intro z hz
      by_contra hzS
      exact hno ⟨z, hz, hzS⟩
    have hle := Finset.card_le_card hsub
    rw [hT.1, hScard] at hle
    omega
  rcases hrex with ⟨r, hrT, hrS⟩
  have hrv : r ≠ v := by intro h; apply hrS; simp [S, h]
  have hru : r ≠ u := by intro h; apply hrS; simp [S, h]
  have hrw : r ≠ w := by intro h; apply hrS; simp [S, h]
  have hvr1 : hdist v r ≠ 1 := by
    intro h1
    have hrF : r ∈ T.filter (fun w => hdist v w = 1) := Finset.mem_filter.mpr ⟨hrT, h1⟩
    rw [hfilter] at hrF
    simp at hrF
    rcases hrF with h | h
    · exact hru h
    · exact hrw h
  have hvr0 : hdist v r ≠ 0 := by
    intro h0; exact hrv ((hdist_eq_zero_iff v r).mp h0).symm
  have hvr3 : hdist v r ≠ 3 := by
    intro h3
    have hWa : r = antipode v := (hdist_eq_three_iff v r).mp h3
    exact hT.2 v hv (by simpa [hWa] using hrT)
  have hvr : hdist v r = 2 := by
    have hle := hdist_le_three v r
    omega
  have hruDist : hdist u r = 1 := by
    rcases hdist_neighbor_dist_two v u r hvu hvr with h | hanti
    · exact h
    · exfalso
      exact hT.2 u huT (by simpa [hanti] using hrT)
  have hrwDist : hdist w r = 1 := by
    rcases hdist_neighbor_dist_two v w r hvw hvr with h | hanti
    · exact h
    · exfalso
      exact hT.2 w hwT (by simpa [hanti] using hrT)
  have hcard4 : ({v, u, w, r} : Finset Cube3).card = 4 := by
    rw [Finset.card_eq_four]
    exact ⟨v, u, w, r, hvue, hvwe, hrv.symm, huw, hru.symm, hrw.symm, rfl⟩
  have hsub4 : ({v, u, w, r} : Finset Cube3) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hv
    · exact huT
    · exact hwT
    · exact hrT
  have hTeq : T = {v, u, w, r} := (Finset.eq_of_subset_of_card_le hsub4 (by rw [hT.1, hcard4])).symm
  rw [hTeq]
  exact isFace_of_two_neighbors_geometry v u w r hvu hvw huw hvr hruDist hrwDist

theorem transversal_classification (T : Finset Cube3) (hT : IsTransversal T) :
    IsFace T ∨ IsStar T ∨ IsParity T := by
  classical
  have hne : T.Nonempty := by
    apply Finset.card_pos.mp
    rw [hT.1]
    norm_num
  rcases hne with ⟨v, hv⟩
  let N : Finset Cube3 := T.filter (fun w => hdist v w = 1)
  have hvv : hdist v v = 0 := by unfold hdist; simp
  have hvN : v ∉ N := by
    simp [N, hvv]
  have hNsub : N ⊆ T.erase v := by
    intro w hw
    have hw' := hw
    dsimp [N] at hw'
    rw [Finset.mem_filter] at hw'
    rw [Finset.mem_erase]
    constructor
    · intro hwv
      subst hwv
      simp [hdist] at hw'
    · exact hw'.1
  have hle : N.card ≤ 3 := by
    calc
      N.card ≤ (T.erase v).card := Finset.card_le_card hNsub
      _ = 3 := by rw [Finset.card_erase_of_mem hv, hT.1]
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 ∨ N.card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact Or.inr (Or.inr (isParity_of_neighbor_count_zero T hT hv (by simpa [N] using h0)))
  · exact Or.inr (Or.inl (isStar_of_neighbor_count_one T hT hv (by simpa [N] using h1)))
  · exact Or.inl (isFace_of_neighbor_count_two T hT hv (by simpa [N] using h2))
  · exact Or.inr (Or.inl (isStar_of_neighbor_count_three T hT hv (by simpa [N] using h3)))

def bitLabel (a b : Fin q) (i : Fin 2) : Fin q :=
  if i = 0 then a else b

def cubePoint (a b : Fin q) (v : Cube3) : Fin q × Fin q × Fin q :=
  (bitLabel a b v.1, bitLabel a b v.2.1, bitLabel a b v.2.2)

lemma bitLabel_zero (a b : Fin q) : bitLabel a b 0 = a := by simp [bitLabel]

lemma bitLabel_one (a b : Fin q) : bitLabel a b 1 = b := by simp [bitLabel]

lemma bitLabel_inCube (a b : Fin q) (i : Fin 2) : inCube a b (bitLabel a b i) := by
  fin_cases i <;> simp [bitLabel, inCube]

lemma bitLabel_flip (a b : Fin q) (i : Fin 2) :
    bitLabel a b (bitFlip i) = Equiv.swap a b (bitLabel a b i) := by
  fin_cases i <;> simp [bitLabel, bitFlip, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma cubePoint_antipode (a b : Fin q) (v : Cube3) :
    cubePoint a b (antipode v)
      = (Equiv.swap a b (cubePoint a b v).1,
         Equiv.swap a b (cubePoint a b v).2.1,
         Equiv.swap a b (cubePoint a b v).2.2) := by
  rcases v with ⟨x, y, z⟩
  simp [cubePoint, antipode, bitLabel_flip]

noncomputable def cubeSupport (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    Finset Cube3 := by
  classical
  exact Finset.univ.filter (fun v =>
    0 < L (cubePoint a b v).1 (cubePoint a b v).2.1 (cubePoint a b v).2.2)

lemma mem_cubeSupport {L : Fin q → Fin q → Fin q → ℝ} {a b : Fin q} {v : Cube3} :
    v ∈ cubeSupport L a b ↔
      0 < L (cubePoint a b v).1 (cubePoint a b v).2.1 (cubePoint a b v).2.2 := by
  classical
  simp [cubeSupport]

lemma cubeSupport_no_antipode_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hI : Irreducible L) (hC : charge L (Equiv.swap a b) < 3)
    {v : Cube3} (hv : v ∈ cubeSupport L a b) : antipode v ∉ cubeSupport L a b := by
  intro hva
  have hp := (mem_cubeSupport.mp hv)
  have hq := (mem_cubeSupport.mp hva)
  have hpcube : inCube a b (cubePoint a b v).1
      ∧ inCube a b (cubePoint a b v).2.1
      ∧ inCube a b (cubePoint a b v).2.2 := by
    refine ⟨bitLabel_inCube a b v.1, bitLabel_inCube a b v.2.1, bitLabel_inCube a b v.2.2⟩
  have hanti := antipodal_pair_not_supported_of_charge_lt_three hL hab hI hC hpcube hp
  rw [cubePoint_antipode] at hq
  exact hanti hq

lemma card_le_four_of_no_antipode {S : Finset Cube3}
    (hno : ∀ v ∈ S, antipode v ∉ S) : S.card ≤ 4 := by
  classical
  have hcard_image : (S.image antipode).card = S.card :=
    Finset.card_image_of_injective _ antipode_injective
  have hdisj : Disjoint S (S.image antipode) := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    rw [Finset.mem_image] at hxA
    rcases hxA with ⟨y, hyS, hyx⟩
    exact hno y hyS (by rw [hyx]; exact hx)
  have hcard_union : (S ∪ S.image antipode).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_image]
    ring
  have hle := Finset.card_le_card (Finset.subset_univ (S ∪ S.image antipode))
  have huniv : (Finset.univ : Finset Cube3).card = 8 := by simp [Cube3]
  rw [hcard_union, huniv] at hle
  omega

lemma antipode_ne_self (v : Cube3) : antipode v ≠ v := by
  intro h
  have hh := hdist_antipode v
  rw [h] at hh
  have h0 : hdist v v = 0 := by unfold hdist; simp
  omega

lemma exists_transversal_superset {S : Finset Cube3}
    (hno : ∀ v ∈ S, antipode v ∉ S) :
    ∃ T : Finset Cube3, S ⊆ T ∧ IsTransversal T := by
  classical
  have hcardle : S.card ≤ 4 := card_le_four_of_no_antipode hno
  have hmain : ∀ k : ℕ, ∀ S : Finset Cube3,
      4 - S.card = k → (∀ v ∈ S, antipode v ∉ S) →
      ∃ T : Finset Cube3, S ⊆ T ∧ IsTransversal T := by
    intro k
    induction k with
    | zero =>
        intro S hk hnoS
        have hScardle := card_le_four_of_no_antipode hnoS
        have hS4 : S.card = 4 := by omega
        exact ⟨S, Finset.Subset.refl S, hS4, hnoS⟩
    | succ k ih =>
        intro S hk hnoS
        have hScardlt : S.card < 4 := by omega
        have hcardim : (S.image antipode).card = S.card :=
          Finset.card_image_of_injective _ antipode_injective
        have hdisj : Disjoint S (S.image antipode) := by
          rw [Finset.disjoint_left]
          intro x hx hxA
          rw [Finset.mem_image] at hxA
          rcases hxA with ⟨y, hyS, hyx⟩
          exact hnoS y hyS (by rw [hyx]; exact hx)
        have hcardunion : (S ∪ S.image antipode).card = 2 * S.card := by
          rw [Finset.card_union_of_disjoint hdisj, hcardim]
          ring
        have hneq : S ∪ S.image antipode ≠ (Finset.univ : Finset Cube3) := by
          intro hEq
          have hc := congrArg Finset.card hEq
          have huniv : (Finset.univ : Finset Cube3).card = 8 := by simp [Cube3]
          rw [hcardunion, huniv] at hc
          omega
        have hex : ∃ x : Cube3, x ∉ S ∪ S.image antipode := by
          by_contra h
          push_neg at h
          apply hneq
          ext x
          simp [h x]
        rcases hex with ⟨x, hx⟩
        have hxS : x ∉ S := fun h => hx (Finset.mem_union.mpr (Or.inl h))
        have hxI : x ∉ S.image antipode := fun h => hx (Finset.mem_union.mpr (Or.inr h))
        have hantiS : antipode x ∉ S := by
          intro h
          exact hxI (Finset.mem_image.mpr ⟨antipode x, h, antipode_involutive x⟩)
        let S' : Finset Cube3 := insert x S
        have hxanti : antipode x ≠ x := antipode_ne_self x
        have hno' : ∀ v ∈ S', antipode v ∉ S' := by
          intro v hv
          rw [Finset.mem_insert] at hv
          rw [Finset.mem_insert]
          rcases hv with rfl | hvS
          · intro hanti
            rcases hanti with heq | hmem
            · exact hxanti heq
            · exact hantiS hmem
          · intro hanti
            rcases hanti with heq | hmem
            · exact hxI (Finset.mem_image.mpr ⟨v, hvS, heq⟩)
            · exact hnoS v hvS hmem
        have hS'card : S'.card = S.card + 1 := by
          dsimp [S']
          rw [Finset.card_insert_of_notMem hxS]
        have hk' : 4 - S'.card = k := by omega
        rcases ih S' hk' hno' with ⟨T, hS'T, hT⟩
        exact ⟨T, le_trans (by intro z hz; exact Finset.mem_insert_of_mem hz) hS'T, hT⟩
  exact hmain (4 - S.card) S rfl hno

lemma cubeSupport_classification_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hI : Irreducible L) (hC : charge L (Equiv.swap a b) < 3) :
    ∃ T : Finset Cube3, cubeSupport L a b ⊆ T
      ∧ (IsFace T ∨ IsStar T ∨ IsParity T) := by
  have hno : ∀ v ∈ cubeSupport L a b, antipode v ∉ cubeSupport L a b := by
    intro v hv
    exact cubeSupport_no_antipode_of_charge_lt_three hL hab hI hC hv
  rcases exists_transversal_superset hno with ⟨T, hsub, hT⟩
  exact ⟨T, hsub, transversal_classification T hT⟩

def coordBit (i : Fin 3) (v : Cube3) : Fin 2 :=
  if i = 0 then v.1 else if i = 1 then v.2.1 else v.2.2

lemma isFace_exists_absent_coord (T : Finset Cube3) (h : IsFace T) :
    ∃ i : Fin 3, ∃ val : Fin 2, ∀ v ∈ T, coordBit i v ≠ val := by
  rcases h with h | h | h | h | h | h
  · refine ⟨0, 1, ?_⟩
    intro v hv
    have hv0 : v.1 = 0 := (h v).mp hv
    simp [coordBit, hv0]
  · refine ⟨0, 0, ?_⟩
    intro v hv
    have hv1 : v.1 = 1 := (h v).mp hv
    simp [coordBit, hv1]
  · refine ⟨1, 1, ?_⟩
    intro v hv
    have hv0 : v.2.1 = 0 := (h v).mp hv
    simp [coordBit, hv0]
  · refine ⟨1, 0, ?_⟩
    intro v hv
    have hv1 : v.2.1 = 1 := (h v).mp hv
    simp [coordBit, hv1]
  · refine ⟨2, 1, ?_⟩
    intro v hv
    have hv0 : v.2.2 = 0 := (h v).mp hv
    simp [coordBit, hv0]
  · refine ⟨2, 0, ?_⟩
    intro v hv
    have hv1 : v.2.2 = 1 := (h v).mp hv
    simp [coordBit, hv1]

def bitOfLabel (a b x : Fin q) : Fin 2 :=
  if x = a then 0 else 1

lemma bitLabel_bitOfLabel {a b x : Fin q} (hab : a ≠ b) (hx : inCube a b x) :
    bitLabel a b (bitOfLabel a b x) = x := by
  rcases hx with rfl | rfl <;> simp [bitOfLabel, bitLabel, hab.symm]

lemma bitLabel_bitOfLabel_of_ne {a b : Fin q} (hab : a ≠ b) (i : Fin 2) :
    bitOfLabel a b (bitLabel a b i) = i := by
  fin_cases i <;> simp [bitOfLabel, bitLabel, hab, hab.symm]

lemma one_le_mixedMass_of_absent_first (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) {val : Fin 2}
    (habs : ∀ v ∈ T, coordBit 0 v ≠ val) :
    1 ≤ mixedMass L a b := by
  classical
  let c : Fin q := bitLabel a b val
  have hcCube : inCube a b c := bitLabel_inCube a b val
  have hsum : (∑ y : Fin q, ∑ z : Fin q, L c y z) = 1 := hL.2.1 c
  have hlow : (∑ y : Fin q, ∑ z : Fin q, L c y z) ≤ mixedMass L a b := by
    have hterm : ∀ y z : Fin q,
        L c y z ≤ L c y z * (if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
          then (1 : ℝ) else 0) := by
      intro y z
      by_cases hm : ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
      · simp [hm]
      · have hall : inCube a b c ∧ inCube a b y ∧ inCube a b z := by
          by_contra hall
          exact hm ⟨Or.inl hcCube, hall⟩
        have hy : inCube a b y := hall.2.1
        have hz : inCube a b z := hall.2.2
        by_cases hpos : L c y z = 0
        · simp [hm, hpos]
        · exfalso
          let v : Cube3 := (val, bitOfLabel a b y, bitOfLabel a b z)
          have hvpoint : cubePoint a b v = (c, y, z) := by
            dsimp [v, cubePoint, c]
            rw [bitLabel_bitOfLabel hab hy, bitLabel_bitOfLabel hab hz]
          have hvsupp : v ∈ cubeSupport L a b := by
            rw [mem_cubeSupport, hvpoint]
            exact lt_of_le_of_ne (hL.1 c y z) (Ne.symm hpos)
          have hvT : v ∈ T := hsub hvsupp
          have hneq := habs v hvT
          exact hneq (by rfl)
    calc
      (∑ y : Fin q, ∑ z : Fin q, L c y z)
          ≤ ∑ y : Fin q, ∑ z : Fin q,
              L c y z * (if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
                ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
                then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro y _
            apply Finset.sum_le_sum
            intro z _
            exact hterm y z
      _ ≤ mixedMass L a b := by
            unfold mixedMass
            exact Finset.single_le_sum
              (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q,
                L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                  ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
                  then (1 : ℝ) else 0))
              (by
                intro x _
                apply Finset.sum_nonneg
                intro y _
                apply Finset.sum_nonneg
                intro z _
                split_ifs <;> simp [hL.1 x y z])
              (Finset.mem_univ c)
  rw [hsum] at hlow
  exact hlow

lemma one_le_mixedMass_of_absent_second (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) {val : Fin 2}
    (habs : ∀ v ∈ T, coordBit 1 v ≠ val) :
    1 ≤ mixedMass L a b := by
  classical
  let c : Fin q := bitLabel a b val
  have hcCube : inCube a b c := bitLabel_inCube a b val
  have hsum : (∑ x : Fin q, ∑ z : Fin q, L x c z) = 1 := hL.2.2.1 c
  have hlow : (∑ x : Fin q, ∑ z : Fin q, L x c z) ≤ mixedMass L a b := by
    have hterm : ∀ x z : Fin q,
        L x c z ≤ L x c z * (if ((inCube a b x ∨ inCube a b c ∨ inCube a b z)
          ∧ ¬ (inCube a b x ∧ inCube a b c ∧ inCube a b z))
          then (1 : ℝ) else 0) := by
      intro x z
      by_cases hm : ((inCube a b x ∨ inCube a b c ∨ inCube a b z)
          ∧ ¬ (inCube a b x ∧ inCube a b c ∧ inCube a b z))
      · simp [hm]
      · have hall : inCube a b x ∧ inCube a b c ∧ inCube a b z := by
          by_contra hall
          exact hm ⟨Or.inr (Or.inl hcCube), hall⟩
        have hx : inCube a b x := hall.1
        have hz : inCube a b z := hall.2.2
        by_cases hpos : L x c z = 0
        · simp [hm, hpos]
        · exfalso
          let v : Cube3 := (bitOfLabel a b x, val, bitOfLabel a b z)
          have hvpoint : cubePoint a b v = (x, c, z) := by
            dsimp [v, cubePoint, c]
            rw [bitLabel_bitOfLabel hab hx, bitLabel_bitOfLabel hab hz]
          have hvsupp : v ∈ cubeSupport L a b := by
            rw [mem_cubeSupport, hvpoint]
            exact lt_of_le_of_ne (hL.1 x c z) (Ne.symm hpos)
          have hvT : v ∈ T := hsub hvsupp
          have hneq := habs v hvT
          exact hneq (by simp [coordBit, v])
    calc
      (∑ x : Fin q, ∑ z : Fin q, L x c z)
          ≤ ∑ x : Fin q, ∑ z : Fin q,
              L x c z * (if ((inCube a b x ∨ inCube a b c ∨ inCube a b z)
                ∧ ¬ (inCube a b x ∧ inCube a b c ∧ inCube a b z))
                then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro x _
            apply Finset.sum_le_sum
            intro z _
            exact hterm x z
      _ ≤ mixedMass L a b := by
            unfold mixedMass
            apply Finset.sum_le_sum
            intro x _
            exact Finset.single_le_sum
              (f := fun y : Fin q => ∑ z : Fin q,
                L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                  ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
                  then (1 : ℝ) else 0))
              (by
                intro y _
                apply Finset.sum_nonneg
                intro z _
                split_ifs <;> simp [hL.1 x y z])
              (Finset.mem_univ c)
  rw [hsum] at hlow
  exact hlow

lemma one_le_mixedMass_of_absent_third (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) {val : Fin 2}
    (habs : ∀ v ∈ T, coordBit 2 v ≠ val) :
    1 ≤ mixedMass L a b := by
  classical
  let c : Fin q := bitLabel a b val
  have hcCube : inCube a b c := bitLabel_inCube a b val
  have hsum : (∑ x : Fin q, ∑ y : Fin q, L x y c) = 1 := hL.2.2.2 c
  have hlow : (∑ x : Fin q, ∑ y : Fin q, L x y c) ≤ mixedMass L a b := by
    have hterm : ∀ x y : Fin q,
        L x y c ≤ L x y c * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b c)
          ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b c))
          then (1 : ℝ) else 0) := by
      intro x y
      by_cases hm : ((inCube a b x ∨ inCube a b y ∨ inCube a b c)
          ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b c))
      · simp [hm]
      · have hall : inCube a b x ∧ inCube a b y ∧ inCube a b c := by
          by_contra hall
          exact hm ⟨Or.inr (Or.inr hcCube), hall⟩
        have hx : inCube a b x := hall.1
        have hy : inCube a b y := hall.2.1
        by_cases hpos : L x y c = 0
        · simp [hm, hpos]
        · exfalso
          let v : Cube3 := (bitOfLabel a b x, bitOfLabel a b y, val)
          have hvpoint : cubePoint a b v = (x, y, c) := by
            dsimp [v, cubePoint, c]
            rw [bitLabel_bitOfLabel hab hx, bitLabel_bitOfLabel hab hy]
          have hvsupp : v ∈ cubeSupport L a b := by
            rw [mem_cubeSupport, hvpoint]
            exact lt_of_le_of_ne (hL.1 x y c) (Ne.symm hpos)
          have hvT : v ∈ T := hsub hvsupp
          have hneq := habs v hvT
          exact hneq (by simp [coordBit, v])
    calc
      (∑ x : Fin q, ∑ y : Fin q, L x y c)
          ≤ ∑ x : Fin q, ∑ y : Fin q,
              L x y c * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b c)
                ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b c))
                then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro x _
            apply Finset.sum_le_sum
            intro y _
            exact hterm x y
      _ ≤ mixedMass L a b := by
            unfold mixedMass
            apply Finset.sum_le_sum
            intro x _
            apply Finset.sum_le_sum
            intro y _
            exact Finset.single_le_sum
              (f := fun z : Fin q =>
                L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                  ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
                  then (1 : ℝ) else 0))
              (by
                intro z _
                split_ifs <;> simp [hL.1 x y z])
              (Finset.mem_univ c)
  rw [hsum] at hlow
  exact hlow

lemma charge_swap_ge_three_of_face
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hI : Irreducible L) {T : Finset Cube3} (hsub : cubeSupport L a b ⊆ T)
    (hT : IsFace T) :
    3 ≤ charge L (Equiv.swap a b) := by
  by_contra hge
  have hC : charge L (Equiv.swap a b) < 3 := lt_of_not_ge hge
  have hs : mixedMass L a b < 3 / 4 :=
    mixedMass_lt_three_quarters_of_charge_lt_three hL hab hC
  rcases isFace_exists_absent_coord T hT with ⟨i, val, habs⟩
  have h1 : 1 ≤ mixedMass L a b := by
    fin_cases i
    · exact one_le_mixedMass_of_absent_first L hL hab hsub habs
    · exact one_le_mixedMass_of_absent_second L hL hab hsub habs
    · exact one_le_mixedMass_of_absent_third L hL hab hsub habs
  linarith

end UniformTuran
