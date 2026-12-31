import MathPaper.UniformTuran.Construction

/-!
# Counting pair-avoiding words

For a fixed-point-free involution `p` on a finite colour type, we count the
words `y : Fin k → γ` satisfying `y_j ≠ p(y_i)` for all `i < j`.
The coordinate change `c_i = p^i(y_i)` relates these to the label-map palette
of the even construction.
-/

namespace UniformTuran

open Finset

/-- `p`-avoiding word: no later letter is `p` of an earlier one. -/
def PAvoid {γ : Type*} (p : γ → γ) {k : ℕ} (y : Fin k → γ) : Prop :=
  ∀ i j : Fin k, i < j → y j ≠ p (y i)

/-- The finset of all `p`-avoiding words of length `k`. -/
noncomputable def pAvoidWords {γ : Type*} [Fintype γ] [DecidableEq γ] (p : γ → γ) (k : ℕ) :
    Finset (Fin k → γ) := by
  classical
  exact Finset.univ.filter (fun y => PAvoid p y)

lemma mem_pAvoidWords {γ : Type*} [Fintype γ] [DecidableEq γ] (p : γ → γ) {k : ℕ}
    (y : Fin k → γ) : y ∈ pAvoidWords p k ↔ PAvoid p y := by
  simp [pAvoidWords]

/-- For an involution, adding an even number to the iterate does nothing. -/
lemma iterate_add_two_mul_apply {γ : Type*} {p : γ → γ} (hp2 : p^[2] = id)
    (a b : ℕ) (x : γ) : p^[a + 2 * b] x = p^[a] x := by
  induction b with
  | zero => simp
  | succ b ih =>
      have h : a + 2 * (b + 1) = (a + 2 * b) + 2 := by omega
      rw [h, Function.iterate_add_apply, hp2]
      simpa using ih

/-- The first direction of the coordinate change: a word allowed by the
iterate-of-`p` label palette is `p`-avoiding after multiplying the `i`-th
letter by `p^i`. -/
lemma pAvoid_of_labelAllowed {k q : ℕ}
    {p : Fin q → Fin q} (hp : Function.Involutive p) (c : Fin k → Fin q)
    (hc : c ∈ labelAllowed k q (fun s => p^[s])) :
    PAvoid p (fun i : Fin k => p^[i.val] (c i)) := by
  rw [mem_labelAllowed] at hc
  have hp2 : p^[2] = id := (Function.involutive_iff_iter_2_eq_id.mp hp)
  intro i j hij hEq
  have hEq' : p^[j.val] (c j) = p^[i.val + 1] (c i) := by
    have h1 : p (p^[i.val] (c i)) = p^[i.val + 1] (c i) := by
      rw [Function.iterate_succ_apply']
    rw [← h1]
    exact hEq
  have h2 := congrArg (p^[j.val - i.val]) hEq'
  have hleft : p^[j.val - i.val] (p^[j.val] (c j)) = p^[i.val] (c j) := by
    rw [← Function.iterate_add_apply]
    have hex : (j.val - i.val) + j.val = i.val + 2 * (j.val - i.val) := by omega
    rw [hex]
    exact iterate_add_two_mul_apply hp2 i.val (j.val - i.val) (c j)
  have hright : p^[j.val - i.val] (p^[i.val + 1] (c i)) = p^[j.val - 1] (c i) := by
    rw [← Function.iterate_add_apply]
    have hex : (j.val - i.val) + (i.val + 1) = (j.val - 1) + 2 * 1 := by omega
    rw [hex]
    exact iterate_add_two_mul_apply hp2 (j.val - 1) 1 (c i)
  rw [hleft, hright] at h2
  exact hc i j hij h2.symm

/-- The converse direction: a `p`-avoiding word becomes allowed by the
iterate-of-`p` label palette after multiplying its `i`-th letter by `p^i`. -/
lemma labelAllowed_of_pAvoid {k q : ℕ}
    {p : Fin q → Fin q} (hp : Function.Involutive p) (y : Fin k → Fin q)
    (hy : PAvoid p y) :
    (fun i : Fin k => p^[i.val] (y i)) ∈ labelAllowed k q (fun s => p^[s]) := by
  rw [mem_labelAllowed]
  have hp2 : p^[2] = id := (Function.involutive_iff_iter_2_eq_id.mp hp)
  intro i j hij hEq
  have h1 := hEq
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
  have h2 := congrArg (p^[i.val + j.val]) h1
  have hl : p^[i.val + j.val] (p^[(j.val - 1) + i.val] (y i)) = p (y i) := by
    rw [← Function.iterate_add_apply]
    have hex : (i.val + j.val) + ((j.val - 1) + i.val) = 1 + 2 * (i.val + j.val - 1) := by omega
    rw [hex]
    exact iterate_add_two_mul_apply hp2 1 (i.val + j.val - 1) (y i)
  have hr : p^[i.val + j.val] (p^[i.val + j.val] (y j)) = y j := by
    rw [← Function.iterate_add_apply]
    have hex : (i.val + j.val) + (i.val + j.val) = 0 + 2 * (i.val + j.val) := by omega
    rw [hex]
    exact iterate_add_two_mul_apply hp2 0 (i.val + j.val) (y j)
  rw [hl, hr] at h2
  exact hy i j hij h2.symm

/-- The two sets of words have the same cardinality: the coordinate change
`c_i ↦ p^i(c_i)` is an involution. -/
theorem card_labelAllowed_eq_pAvoidWords {k q : ℕ}
    {p : Fin q → Fin q} (hp : Function.Involutive p) :
    (labelAllowed k q (fun s => p^[s])).card = (pAvoidWords p k).card := by
  classical
  have hp2 : p^[2] = id := Function.involutive_iff_iter_2_eq_id.mp hp
  refine Finset.card_bij (fun c _ => (fun i : Fin k => p^[i.val] (c i))) ?_ ?_ ?_
  · intro c hc
    exact (mem_pAvoidWords p _).mpr (pAvoid_of_labelAllowed hp c hc)
  · intro c1 hc1 c2 hc2 hEq
    funext i
    have hi := congrFun hEq i
    have hi' := congrArg (p^[i.val]) hi
    have hc1i : p^[i.val] (p^[i.val] (c1 i)) = c1 i := by
      rw [← Function.iterate_add_apply]
      have hex : i.val + i.val = 0 + 2 * i.val := by omega
      rw [hex]
      exact iterate_add_two_mul_apply hp2 0 i.val (c1 i)
    have hc2i : p^[i.val] (p^[i.val] (c2 i)) = c2 i := by
      rw [← Function.iterate_add_apply]
      have hex : i.val + i.val = 0 + 2 * i.val := by omega
      rw [hex]
      exact iterate_add_two_mul_apply hp2 0 i.val (c2 i)
    rw [hc1i, hc2i] at hi'
    exact hi'
  · intro y hy
    refine ⟨fun i : Fin k => p^[i.val] (y i), ?_, ?_⟩
    · exact labelAllowed_of_pAvoid hp y ((mem_pAvoidWords p _).mp hy)
    · funext i
      show p^[i.val] (p^[i.val] (y i)) = y i
      rw [← Function.iterate_add_apply]
      have hex : i.val + i.val = 0 + 2 * i.val := by omega
      rw [hex]
      exact iterate_add_two_mul_apply hp2 0 i.val (y i)

end UniformTuran