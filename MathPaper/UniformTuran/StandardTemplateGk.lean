import MathPaper.UniformTuran.Section7LocalExact
import MathPaper.UniformTuran.OddConstruction
import MathPaper.UniformTuran.ForestPolynomialExtend
import MathPaper.UniformTuran.ClosureFunctional
import MathPaper.UniformTuran.ForestRank

/-!
# Standard template density equals `G_k` and `B_k - G_k(1) = O_k(q⁻²)`

This module establishes Bridge 5 for Theorem 1.1 (`thm_main`):
1. Sign-independent count of avoiding words over a 3-cycle: for any choice of
   steps `τ : Fin r → (Fin 3 → Fin 3)` with `τ v ∈ {p3, pc3}`, the number of
   words `z : Fin r → Fin 3` with `∀ u < v, z v ≠ τ v (z u)` is `exWeight r`.
2. For any `StandardTemplateChain p P` with `GoodMatchingLaw p p⁻¹` and any
   weight vector `w` constant on `E = standardExceptional p` (value `b`) and
   on `O = standardOrdinary p` (value `a`),
   `rowGaugeDensity P (constantRowLaw w)` equals the `G_k` polynomial sum,
   so `= Gk (m + 1) q (b / a)` if `0 < a` and `= 3(m+1)/3^(m+1)` if `a = 0`.
3. `Bk_sub_Gk_one_le`: `|Bk k q - Gk k q 1| ≤ 2 * 2^(k choose 2) * (q : ℝ)⁻¹ ^ 2`
   (in particular `Bk k q ≤ Gk k q 1 + C_k * q⁻²`).
-/

namespace UniformTuran

open Finset
open scoped Classical

/-! ### Section 1: Sign-independent three-cycle word count -/

/-- A word `z : Fin r → Fin 3` avoiding the position-dependent step `τ`. -/
def StepAvoid3 {r : ℕ} (τ : Fin r → Fin 3 → Fin 3) (z : Fin r → Fin 3) : Prop :=
  ∀ u v : Fin r, u.val < v.val → z v ≠ τ v (z u)

private lemma pc3_p3_eq (x : Fin 3) : pc3 (p3 x) = x := by
  fin_cases x <;> rfl

private lemma p3_inj : Function.Injective p3 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [p3] at h ⊢

private lemma pc3_inj : Function.Injective pc3 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [pc3] at h ⊢

private lemma step3_ne_self {f : Fin 3 → Fin 3} (hf : f = p3 ∨ f = pc3) (x : Fin 3) :
    f x ≠ x := by
  rcases hf with rfl | rfl
  · exact p3_ne_self x
  · exact pc3_ne_self x

private lemma step3_other_two {f : Fin 3 → Fin 3} (hf : f = p3 ∨ f = pc3)
    (c1 c2 : Fin 3) (hne : c1 ≠ c2) :
    ∃! x : Fin 3, x ≠ f c1 ∧ x ≠ f c2 ∧ (x = c1 ∨ x = c2) := by
  have h1 : ∀ a b : Fin 3, a ≠ b → ∃! x : Fin 3, x ≠ p3 a ∧ x ≠ p3 b ∧ (x = a ∨ x = b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | skip
    · exact ⟨0, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
    · exact ⟨2, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
    · exact ⟨0, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
    · exact ⟨1, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
    · exact ⟨2, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
    · exact ⟨1, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
  have h2 : ∀ a b : Fin 3, a ≠ b → ∃! x : Fin 3, x ≠ pc3 a ∧ x ≠ pc3 b ∧ (x = a ∨ x = b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | skip
    · exact ⟨1, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
    · exact ⟨0, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
    · exact ⟨1, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
    · exact ⟨2, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
    · exact ⟨0, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
    · exact ⟨2, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
  rcases hf with rfl | rfl
  · exact h1 c1 c2 hne
  · exact h2 c1 c2 hne

private lemma card_stepAvoid3_all (r : ℕ) (hr : 1 ≤ r)
    (τ : Fin r → Fin 3 → Fin 3) (hτ : ∀ v, τ v = p3 ∨ τ v = pc3) :
    let S := (Finset.univ : Finset (Fin r → Fin 3)).filter (fun z => StepAvoid3 τ z)
    let S1 := S.filter (fun z => ∀ u v : Fin r, z u = z v)
    let S2 := S.filter (fun z => ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ u : Fin r, z u = c1 ∨ z u = c2) ∧ (∃ u, z u = c1) ∧ (∃ v, z v = c2))
    S1.card = 3 ∧ S2.card = 3 * (r - 1) ∧ S = S1 ∪ S2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    intro S S1 S2
    have hS_univ : S = Finset.univ := by
      ext z; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro u v huv; omega
    have hS1_eq : S1 = S := by
      ext z; simp only [S1, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u v; congr 1; omega
    have hS2_eq : S2 = ∅ := by
      ext z; simp only [S2, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, c1, c2, hne, _, ⟨u, hu⟩, ⟨v, hv⟩⟩
      have : u = v := Fin.ext (by omega)
      exact hne (hu.symm.trans (this ▸ hv))
    refine ⟨?_, ?_, ?_⟩
    · rw [hS1_eq, hS_univ, Finset.card_univ, Fintype.card_pi_const]
      simp
    · rw [hS2_eq, Finset.card_empty]
    · rw [hS1_eq, hS2_eq, Finset.union_empty]
  | succ m ih =>
    intro S S1 S2
    let r' : ℕ := m + 1
    let τ' : Fin r' → Fin 3 → Fin 3 := fun v => τ ⟨v.val, by omega⟩
    have hτ' : ∀ v, τ' v = p3 ∨ τ' v = pc3 := fun v => hτ ⟨v.val, by omega⟩
    obtain ⟨ih1, ih2, ihU⟩ := ih (by omega) τ' hτ'
    let S' := (Finset.univ : Finset (Fin r' → Fin 3)).filter (fun z => StepAvoid3 τ' z)
    let S1' := S'.filter (fun z => ∀ u v : Fin r', z u = z v)
    let S2' := S'.filter (fun z => ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ u : Fin r', z u = c1 ∨ z u = c2) ∧ (∃ u, z u = c1) ∧ (∃ v, z v = c2))
    have hih1 : S1'.card = 3 := ih1
    have hih2 : S2'.card = 3 * (r' - 1) := ih2
    have hihU : S' = S1' ∪ S2' := ihU
    let last : Fin (r' + 1) := ⟨r', by omega⟩
    let init : (Fin (r' + 1) → Fin 3) → (Fin r' → Fin 3) := fun z u => z ⟨u.val, by omega⟩
    let snoc : (Fin r' → Fin 3) → Fin 3 → (Fin (r' + 1) → Fin 3) := fun z x v =>
      if hv : v.val < r' then z ⟨v.val, hv⟩ else x
    have hinit_snoc : ∀ z x, init (snoc z x) = z := fun z x => by
      funext u; simp [init, snoc, u.isLt]
    have hsnoc_last : ∀ z x, snoc z x last = x := fun z x => by
      simp [snoc, last]
    have hsnoc_init : ∀ w, snoc (init w) (w last) = w := fun w => by
      funext v; simp only [snoc, init]
      by_cases hv : v.val < r'
      · simp [hv]
      · simp [hv]; congr 1; apply Fin.ext; have := v.isLt; dsimp [last]; omega
    have hmem_iff : ∀ z x, snoc z x ∈ S ↔ z ∈ S' ∧ ∀ u : Fin r', x ≠ τ last (z u) := by
      intro z x
      change (snoc z x ∈ Finset.univ.filter (fun w => StepAvoid3 τ w))
        ↔ (z ∈ Finset.univ.filter (fun w => StepAvoid3 τ' w)) ∧ ∀ u : Fin r', x ≠ τ last (z u)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun u v huv => ?_, fun u => ?_⟩
        · have := h ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ huv
          simpa [snoc, u.isLt, v.isLt, τ'] using this
        · have := h ⟨u.val, by omega⟩ last u.isLt
          simpa [snoc, u.isLt, last] using this
      · rintro ⟨hz, hx⟩ u v huv
        by_cases hv : v.val < r'
        · have hu : u.val < r' := by omega
          simpa [snoc, hu, hv, τ'] using hz ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
        · have hu : u.val < r' := by have := v.isLt; omega
          have hveq : v = last := Fin.ext (by have := v.isLt; dsimp [last]; omega)
          subst hveq
          simpa [snoc, hu, last] using hx ⟨u.val, hu⟩
    -- Helper: for a 1-valued word `z` with constant value `c`, valid extensions are `c` (1-val) and `other` (2-val).
    have hS1_mem_eq : ∀ z ∈ S1, ∃ c : Fin 3, z = fun _ => c := by
      intro z hz
      have hconst := (Finset.mem_filter.mp hz).2
      refine ⟨z ⟨0, by omega⟩, funext fun v => hconst v ⟨0, by omega⟩⟩
    have hS1_card : S1.card = 3 := by
      calc S1.card = (Finset.univ : Finset (Fin 3)).card := by
            symm
            refine Finset.card_bij (fun (c : Fin 3) _ => fun _ : Fin (r' + 1) => c) ?_ ?_ ?_
            · intro c _
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun _ _ => rfl⟩
              exact fun _ v _ => (step3_ne_self (hτ v) c).symm
            · intro c1 _ c2 _ h; exact congrFun h ⟨0, by omega⟩
            · intro z hz
              obtain ⟨c, rfl⟩ := hS1_mem_eq z hz
              exact ⟨c, Finset.mem_univ c, rfl⟩
        _ = 3 := by simp
    -- Partition S2 by `init z ∈ S1'` vs `init z ∈ S2'`.
    let S2_from1 := S2.filter (fun z => init z ∈ S1')
    let S2_from2 := S2.filter (fun z => init z ∈ S2')
    have hdisj_12' : Disjoint S1' S2' := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hconst := (Finset.mem_filter.mp h1).2
      obtain ⟨_, c1, c2, hne, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp h2
      exact hne (hu.symm.trans ((hconst u v).trans hv))
    have hS2_part : S2 = S2_from1 ∪ S2_from2 := by
      ext z; simp only [S2_from1, S2_from2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        have hiz : init z ∈ S' := by
          have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
          exact ((hmem_iff (init z) (z last)).mp (by rwa [hsnoc_init])).1
        rw [hihU, Finset.mem_union] at hiz
        exact hiz.imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hS2_disj : Disjoint S2_from1 S2_from2 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact Finset.disjoint_left.mp hdisj_12' (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hS2_from1_card : S2_from1.card = 3 := by
      have hother : ∀ c : Fin 3, ∃! x : Fin 3, x ≠ c ∧ x ≠ τ last c := by
        intro c
        rcases hτ last with h | h <;> rw [h] <;> fin_cases c
        · exact ⟨2, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
        · exact ⟨0, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
        · exact ⟨1, by simp [p3], fun x hx => by fin_cases x <;> simp [p3] at hx ⊢⟩
        · exact ⟨1, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
        · exact ⟨2, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
        · exact ⟨0, by simp [pc3], fun x hx => by fin_cases x <;> simp [pc3] at hx ⊢⟩
      calc S2_from1.card = (Finset.univ : Finset (Fin 3)).card := by
            symm
            refine Finset.card_bij
              (fun (c : Fin 3) _ => snoc (fun _ => c) (Classical.choose (hother c))) ?_ ?_ ?_
            · intro c _
              have hx := (Classical.choose_spec (hother c)).1
              have hsn_mem : snoc (fun _ => c) (Classical.choose (hother c)) ∈ S :=
                (hmem_iff _ _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ v _ => (step3_ne_self (hτ' v) c).symm⟩,
                  fun _ => hx.2⟩
              have hiz_mem : init (snoc (fun _ => c) (Classical.choose (hother c))) ∈ S1' := by
                have hio : init (snoc (fun _ => c) (Classical.choose (hother c))) = fun _ => c :=
                  hinit_snoc (fun _ => c) (Classical.choose (hother c))
                rw [hio]
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun _ v _ => (step3_ne_self (hτ' v) c).symm⟩, fun _ _ => rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsn_mem, ?_⟩, hiz_mem⟩
              refine ⟨c, Classical.choose (hother c), hx.1.symm, ?_, ⟨⟨0, by omega⟩, ?_⟩, ⟨last, ?_⟩⟩
              · intro u; simp only [snoc]
                by_cases hu : u.val < r' <;> simp [hu]
              · simp [snoc, show (0 : ℕ) < r' by omega]
              · simp [hsnoc_last]
            · intro c1 _ c2 _ h
              have := congrFun h ⟨0, by omega⟩
              simpa [snoc, show (0 : ℕ) < r' by omega] using this
            · intro z hz
              obtain ⟨hz2, hiz1⟩ := Finset.mem_filter.mp hz
              obtain ⟨hzS, c1, c2, hne, hvals, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hz2
              have hconst := (Finset.mem_filter.mp hiz1).2
              let c := init z ⟨0, by omega⟩
              have hiz_eq : init z = fun _ => c := funext fun t => hconst t ⟨0, by omega⟩
              have hlast_ne_tau : z last ≠ τ last c := by
                have := ((hmem_iff (init z) (z last)).mp (by rwa [hsnoc_init])).2 ⟨0, by omega⟩
                simpa [c] using this
              have hlast_ne_c : z last ≠ c := by
                intro hlc
                have hall : ∀ t : Fin (r' + 1), z t = c := by
                  intro t
                  by_cases ht : t.val < r'
                  · exact hconst ⟨t.val, ht⟩ ⟨0, by omega⟩
                  · have : t = last := Fin.ext (by have := t.isLt; dsimp [last]; omega); subst this; exact hlc
                exact hne (hu.symm.trans ((hall u).trans ((hall v).symm.trans hv)))
              have hx_eq : z last = Classical.choose (hother c) :=
                (Classical.choose_spec (hother c)).2 (z last) ⟨hlast_ne_c, hlast_ne_tau⟩
              refine ⟨c, Finset.mem_univ c, ?_⟩
              rw [← hx_eq, ← hiz_eq, hsnoc_init]
        _ = 3 := by simp
    have hS2_from2_card : S2_from2.card = S2'.card := by
      have hext : ∀ z ∈ S2', ∃! x : Fin 3, snoc z x ∈ S2 := by
        intro z hz
        obtain ⟨hzS', c1, c2, hne, hvals, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := Finset.mem_filter.mp hz
        obtain ⟨x0, hx0, huniq⟩ := step3_other_two (hτ last) c1 c2 hne
        refine ⟨x0, ?_, ?_⟩
        · have hsn_mem : snoc z x0 ∈ S := (hmem_iff z x0).mpr ⟨hzS', fun u => by
            rcases hvals u with h | h <;> rw [h]
            · exact hx0.1
            · exact hx0.2.1⟩
          refine Finset.mem_filter.mpr ⟨hsn_mem, c1, c2, hne, ?_,
            ⟨⟨u1.val, by omega⟩, by simpa [snoc, u1.isLt] using hu1⟩,
            ⟨⟨u2.val, by omega⟩, by simpa [snoc, u2.isLt] using hu2⟩⟩
          intro v; simp only [snoc]
          by_cases hv : v.val < r'
          · simp [hv]; exact hvals ⟨v.val, hv⟩
          · simp [hv]; exact hx0.2.2
        · intro x hx
          obtain ⟨hxS, d1, d2, hdne, hdvals, _, _⟩ := Finset.mem_filter.mp hx
          have hforb := ((hmem_iff z x).mp hxS).2
          have h1 : x ≠ τ last c1 := by simpa [hu1] using hforb u1
          have h2 : x ≠ τ last c2 := by simpa [hu2] using hforb u2
          have hxc : x = c1 ∨ x = c2 := by
            have hd_c1 : c1 = d1 ∨ c1 = d2 := by
              have := hdvals ⟨u1.val, by omega⟩; simpa [snoc, u1.isLt, hu1] using this
            have hd_c2 : c2 = d1 ∨ c2 = d2 := by
              have := hdvals ⟨u2.val, by omega⟩; simpa [snoc, u2.isLt, hu2] using this
            have hxl : x = d1 ∨ x = d2 := by
              have := hdvals last; simpa [hsnoc_last] using this
            rcases hd_c1 with rfl | rfl <;> rcases hd_c2 with h' | h'
            · exact absurd h'.symm hne
            · rw [← h'] at hxl; exact hxl
            · rw [← h'] at hxl; exact hxl.symm
            · exact absurd h'.symm hne
          exact huniq x ⟨h1, h2, hxc⟩
      symm
      refine Finset.card_bij
        (fun z hz => snoc z (Classical.choose (hext z hz))) ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_filter.mpr ⟨(Classical.choose_spec (hext z hz)).1, by rwa [hinit_snoc]⟩
      · intro z1 hz1 z2 hz2 h
        have := congrArg init h
        simpa [hinit_snoc] using this
      · intro w hw
        obtain ⟨hw2, hi2⟩ := Finset.mem_filter.mp hw
        have hw_mem : snoc (init w) (w last) ∈ S2 := by rwa [hsnoc_init]
        have heq_last : w last = Classical.choose (hext (init w) hi2) :=
          (Classical.choose_spec (hext (init w) hi2)).2 (w last) hw_mem
        exact ⟨init w, hi2, by rw [← heq_last, hsnoc_init]⟩
    have hS_eq : S = S1 ∪ S2 := by
      ext w; simp only [Finset.mem_union]
      constructor
      · intro hw
        have hiz : init w ∈ S' := ((hmem_iff (init w) (w last)).mp (by rwa [hsnoc_init])).1
        rw [hihU, Finset.mem_union] at hiz
        rcases hiz with h1 | h2
        · have hconst := (Finset.mem_filter.mp h1).2
          let c := init w ⟨0, by omega⟩
          by_cases hlast : w last = c
          · left
            refine Finset.mem_filter.mpr ⟨hw, fun u v => ?_⟩
            have hu : w u = c := by
              by_cases hlt : u.val < r'
              · exact hconst ⟨u.val, hlt⟩ ⟨0, by omega⟩
              · have : u = last := Fin.ext (by have := u.isLt; dsimp [last]; omega); subst this; exact hlast
            have hv : w v = c := by
              by_cases hlt : v.val < r'
              · exact hconst ⟨v.val, hlt⟩ ⟨0, by omega⟩
              · have : v = last := Fin.ext (by have := v.isLt; dsimp [last]; omega); subst this; exact hlast
            exact hu.trans hv.symm
          · right
            refine Finset.mem_filter.mpr ⟨hw, c, w last, Ne.symm hlast, ?_,
              ⟨⟨0, by omega⟩, rfl⟩, ⟨last, rfl⟩⟩
            intro u
            by_cases hlt : u.val < r'
            · left; exact hconst ⟨u.val, hlt⟩ ⟨0, by omega⟩
            · right; have : u = last := Fin.ext (by have := u.isLt; dsimp [last]; omega); subst this; rfl
        · right
          obtain ⟨_, c1, c2, hne, hvals, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := Finset.mem_filter.mp h2
          obtain ⟨x0, hx0, huniq⟩ := step3_other_two (hτ last) c1 c2 hne
          have hforb := ((hmem_iff (init w) (w last)).mp (by rwa [hsnoc_init])).2
          have h1 : w last ≠ τ last c1 := by simpa [hu1] using hforb u1
          have h2' : w last ≠ τ last c2 := by simpa [hu2] using hforb u2
          have hwl : w last = c1 ∨ w last = c2 := by
            have hcases : ∀ (f : Fin 3 → Fin 3), (f = p3 ∨ f = pc3) →
                ∀ a b x : Fin 3, a ≠ b → x ≠ f a → x ≠ f b → x = a ∨ x = b := by
              intro f hf a b x hab h1 h2
              rcases hf with rfl | rfl <;> fin_cases a <;> fin_cases b <;> fin_cases x <;>
                simp [p3, pc3] at hab h1 h2 ⊢
            exact hcases (τ last) (hτ last) c1 c2 (w last) hne h1 h2'
          refine Finset.mem_filter.mpr ⟨hw, c1, c2, hne, ?_,
            ⟨⟨u1.val, by omega⟩, hu1⟩, ⟨⟨u2.val, by omega⟩, hu2⟩⟩
          intro u
          by_cases hlt : u.val < r'
          · exact hvals ⟨u.val, hlt⟩
          · have : u = last := Fin.ext (by have := u.isLt; dsimp [last]; omega); subst this; exact hwl
      · rintro (h | h) <;> exact (Finset.mem_filter.mp h).1
    refine ⟨hS1_card, ?_, hS_eq⟩
    rw [hS2_part, Finset.card_union_of_disjoint hS2_disj, hS2_from1_card, hS2_from2_card, hih2]
    dsimp [r']; omega

lemma card_stepAvoid3 (r : ℕ)
    (τ : Fin r → Fin 3 → Fin 3) (hτ : ∀ v, τ v = p3 ∨ τ v = pc3) :
    (((Finset.univ : Finset (Fin r → Fin 3)).filter (fun z => StepAvoid3 τ z)).card : ℝ)
      = exWeight r := by
  classical
  by_cases hr : r = 0
  · subst hr
    have hcard : ((Finset.univ : Finset (Fin 0 → Fin 3)).filter (fun z => StepAvoid3 τ z)).card = 1 := by
      have : (Finset.univ : Finset (Fin 0 → Fin 3)).filter (fun z => StepAvoid3 τ z) = Finset.univ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro u v huv; exact Fin.elim0 u
      rw [this, Finset.card_univ, Fintype.card_pi_const]; simp
    exact_mod_cast (by simpa [exWeight] using hcard)
  · obtain ⟨h1, h2, hU⟩ := card_stepAvoid3_all r (by omega) τ hτ
    let S := (Finset.univ : Finset (Fin r → Fin 3)).filter (fun z => StepAvoid3 τ z)
    let S1 := S.filter (fun z => ∀ u v : Fin r, z u = z v)
    let S2 := S.filter (fun z => ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ u : Fin r, z u = c1 ∨ z u = c2) ∧ (∃ u, z u = c1) ∧ (∃ v, z v = c2))
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hconst := (Finset.mem_filter.mp hz1).2
      obtain ⟨_, c1, c2, hne, _, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hz2
      exact hne (hu.symm.trans ((hconst u v).trans hv))
    have hcard : S.card = 3 * r := by
      rw [show S = S1 ∪ S2 from hU, Finset.card_union_of_disjoint hdisj, h1, h2]; omega
    change (S.card : ℝ) = exWeight r
    rw [hcard, exWeight, if_neg hr]
    push_cast; ring

/-! ### Section 2: Structure of a `StandardTemplateChain` on `E` and `O` -/

private lemma goodMatchingLaw_pow_three_on_E {q : ℕ} {p : Equiv.Perm (Fin q)}
    (hgood : GoodMatchingLaw p (p⁻¹)) :
    ∀ x ∈ standardExceptional p, (p ^ 3) x = x :=
  fun _ hx => pow_three_fix_of_mem_standardExceptional hgood hx

private lemma goodMatchingLaw_pow_two_on_O {q : ℕ} {p : Equiv.Perm (Fin q)} :
    ∀ x ∈ standardOrdinary p, (p ^ 2) x = x :=
  fun _ hx => pow_two_fix_of_mem_standardOrdinary p hx

private lemma goodMatchingLaw_pinv_eq_p_on_O {q : ℕ} {p : Equiv.Perm (Fin q)}
    {x : Fin q} (hx : x ∈ standardOrdinary p) : p⁻¹ x = p x := by
  have h2 : p (p x) = x := by
    have := goodMatchingLaw_pow_two_on_O x hx
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  apply p.injective
  simp [h2]

/-- An equivalence identifying `standardExceptional p` with `Fin 3` so that
`p` acts as `p3` and `p⁻¹` acts as `pc3`. -/
private lemma exists_E_equiv_p3 {q : ℕ} {p : Equiv.Perm (Fin q)}
    (hgood : GoodMatchingLaw p (p⁻¹)) :
    ∃ e : Fin 3 ≃ {x : Fin q // x ∈ standardExceptional p},
      (∀ i : Fin 3, (e (p3 i) : Fin q) = p (e i)) ∧
      (∀ i : Fin 3, (e (pc3 i) : Fin q) = p⁻¹ (e i)) := by
  classical
  have hcard : (standardExceptional p).card = 3 := standardExceptional_card hgood
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (standardExceptional p).card)
  let x1 : Fin q := p x0
  let x2 : Fin q := p x1
  have hx1 : x1 ∈ standardExceptional p := (standardExceptional_preserved p x0).mp hx0
  have hx2 : x2 ∈ standardExceptional p := (standardExceptional_preserved p x1).mp hx1
  have h3 : p x2 = x0 := by
    have := goodMatchingLaw_pow_three_on_E hgood x0 hx0
    simpa [x1, x2, pow_succ, Equiv.Perm.mul_apply] using this
  have h01 : x0 ≠ x1 := (goodMatchingLaw_p_ne_self hgood x0).symm
  have h12 : x1 ≠ x2 := (goodMatchingLaw_p_ne_self hgood x1).symm
  have h20 : x2 ≠ x0 := by
    intro h; rw [← h3] at h; exact goodMatchingLaw_p_ne_self hgood x2 h.symm
  let f : Fin 3 → {x : Fin q // x ∈ standardExceptional p} := fun i =>
    if i.val = 0 then ⟨x0, hx0⟩ else if i.val = 1 then ⟨x1, hx1⟩ else ⟨x2, hx2⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f] at hv ⊢
    · exact absurd hv h01
    · exact absurd hv.symm h20
    · exact absurd hv.symm h01
    · exact absurd hv h12
    · exact absurd hv h20
    · exact absurd hv.symm h12
  have hcard_eq : Fintype.card (Fin 3) = Fintype.card {x : Fin q // x ∈ standardExceptional p} := by
    simp [Fintype.card_coe, hcard]
  let e : Fin 3 ≃ {x : Fin q // x ∈ standardExceptional p} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
  have hp_eq : ∀ i : Fin 3, (e (p3 i) : Fin q) = p (e i) := by
    intro i; fin_cases i
    · change x1 = p x0; rfl
    · change x2 = p x1; rfl
    · change x0 = p x2; exact h3.symm
  refine ⟨e, hp_eq, fun i => ?_⟩
  have h := hp_eq (pc3 i)
  rw [p3_pc3] at h
  have h' := congrArg (fun x => p⁻¹ x) h
  simpa using h'.symm

/-- Extend `P : Fin m → Equiv.Perm (Fin q)` to `Fin (m + 1)` by adding one step
`p * P (m - 1)` at the end. -/
private noncomputable def extendChain {m q : ℕ} (hm : 0 < m)
    (p : Equiv.Perm (Fin q)) (P : Fin m → Equiv.Perm (Fin q)) :
    Fin (m + 1) → Equiv.Perm (Fin q) :=
  fun s => if hs : s.val < m then P ⟨s.val, hs⟩ else p * P ⟨m - 1, by omega⟩

private lemma extendChain_step {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)}
    (hchain : StandardTemplateChain p P)
    {v : Fin (m + 1)} (hv : 0 < v.val) :
    (extendChain hm p P v)⁻¹ * extendChain hm p P ⟨v.val - 1, by have := v.isLt; omega⟩ = p
      ∨ (extendChain hm p P v)⁻¹ * extendChain hm p P ⟨v.val - 1, by have := v.isLt; omega⟩ = p⁻¹ := by
  obtain ⟨exp, hexp⟩ := standardTemplateFamily_of_standardTemplateChain hm hgood hchain
  have hcomm_p : ∀ s : Fin m, P s * p = p * P s := fun s => by
    rw [hexp s, ← pow_succ, ← pow_succ']
  have hcomm_pinv : ∀ s : Fin m, P s * p⁻¹ = p⁻¹ * P s := fun s => by
    have := hcomm_p s
    exact (Commute.inv_right this).eq
  by_cases hlt : v.val < m
  · have hlt' : v.val - 1 < m := by omega
    have hstep := hchain.2 ⟨v.val - 1, hlt'⟩ ⟨v.val, hlt⟩ (by simp; omega)
    simp only [extendChain, dif_pos hlt, dif_pos hlt']
    rcases hstep with h | h
    · right; rw [h, ← hcomm_p]; group
    · left; rw [h, ← hcomm_pinv]; group
  · have heq : v.val = m := by have := v.isLt; omega
    have hlt' : v.val - 1 < m := by omega
    simp only [extendChain, dif_neg hlt, dif_pos hlt']
    have hidx : (⟨v.val - 1, hlt'⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx, ← hcomm_p]; right; group

/-- **Bridge 5a**: For any `StandardTemplateChain p P` and any probability
vector `w` constant on `E = standardExceptional p` (value `b`) and on
`O = standardOrdinary p` (value `a`), the row-gauge density equals the
polynomial sum defining `G_{m+1}(q, b/a)`. -/
theorem rowGaugeDensity_constantRowLaw_groupValue {m q : ℕ} (hm : 0 < m)
    (hq : 3 < q) (hkq : 2 * (m + 1) ≤ q - 3)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (w : Fin q → ℝ) (a b : ℝ)
    (hwE : ∀ z ∈ standardExceptional p, w z = b)
    (hwO : ∀ z ∈ standardOrdinary p, w z = a) :
    rowGaugeDensity P (constantRowLaw (m := m) w)
      = ∑ j ∈ Finset.range (m + 2),
          (Nat.choose (m + 1) j : ℝ) * exWeight j * Pj (m + 1 - j) ((q : ℝ) - 3)
            * b ^ j * a ^ (m + 1 - j) := by
  classical
  let k := m + 1
  let P' := extendChain hm p P
  have hfam := standardTemplateFamily_of_standardTemplateChain hm hgood hchain
  rcases hfam with ⟨exp, hexp⟩
  have hP'_pow : ∀ s : Fin k, ∃ e : ℕ, P' s = p ^ e := fun s => by
    dsimp [P', extendChain]
    split_ifs with hs
    · exact ⟨exp ⟨s.val, hs⟩, hexp ⟨s.val, hs⟩⟩
    · exact ⟨exp ⟨m - 1, by omega⟩ + 1, by rw [hexp ⟨m - 1, by omega⟩, pow_succ']⟩
  have hP'_comm : ∀ s t : Fin k, P' s * P' t = P' t * P' s := fun s t => by
    obtain ⟨e1, he1⟩ := hP'_pow s; obtain ⟨e2, he2⟩ := hP'_pow t
    rw [he1, he2, ← pow_add, ← pow_add, Nat.add_comm]
  have hP'_presE : ∀ s : Fin k, ∀ z : Fin q, z ∈ standardExceptional p ↔ P' s z ∈ standardExceptional p := by
    intro s z
    obtain ⟨e, he⟩ := hP'_pow s
    rw [he]
    suffices ∀ (n : ℕ) (x : Fin q), x ∈ standardExceptional p ↔ (p ^ n) x ∈ standardExceptional p from
      this e z
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih x).trans (standardExceptional_preserved p _)
  have hstep_perm : ∀ v : Fin k, 0 < v.val →
      (P' v)⁻¹ * P' ⟨v.val - 1, by have := v.isLt; omega⟩ = p
        ∨ (P' v)⁻¹ * P' ⟨v.val - 1, by have := v.isLt; omega⟩ = p⁻¹ :=
    fun v hv => extendChain_step hm hgood hchain hv
  let step : Fin k → Equiv.Perm (Fin q) := fun v =>
    if hv : 0 < v.val then (P' v)⁻¹ * P' ⟨v.val - 1, by have := v.isLt; omega⟩ else p
  have hstep_or : ∀ v : Fin k, step v = p ∨ step v = p⁻¹ := fun v => by
    dsimp [step]
    by_cases hv : 0 < v.val
    · rw [dif_pos hv]; exact hstep_perm v hv
    · rw [dif_neg hv]; exact Or.inl rfl
  -- Change of variables: `y i = (P' i)⁻¹ (x i)`
  let cov : (Fin k → Fin q) ≃ (Fin k → Fin q) :=
    { toFun := fun x i => (P' i)⁻¹ (x i)
      invFun := fun y i => P' i (y i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun y => funext fun i => by simp }
  let goodY : (Fin k → Fin q) → Prop := fun y =>
    ∀ u v : Fin k, u.val < v.val → y v ≠ step v (y u)
  have hgood_iff : ∀ y : Fin k → Fin q, rowGaugeConstGood P (cov.symm y) ↔ goodY y := by
    intro y
    unfold rowGaugeConstGood goodY
    constructor
    · intro h u v huv
      have hv0 : 0 < v.val := by omega
      have hu : u.val < m := by omega
      have hvm : v.val - 1 < m := by omega
      have hne := h u v huv
      intro hy
      apply hne
      have hP'v : P' v (y v) = cov.symm y v := rfl
      have hP'u : P' u (y u) = cov.symm y u := rfl
      have hPu : P' u = P ⟨u.val, hu⟩ := dif_pos hu
      have hPvm : P' ⟨v.val - 1, by omega⟩ = P ⟨v.val - 1, hvm⟩ := dif_pos hvm
      have hcomm : P' ⟨v.val - 1, by omega⟩ * P' u = P' u * P' ⟨v.val - 1, by omega⟩ := hP'_comm _ _
      have hrhs : ((P' u)⁻¹ * P' ⟨v.val - 1, by omega⟩) (P' u (y u)) = P' ⟨v.val - 1, by omega⟩ (y u) := by
        simp only [Equiv.Perm.mul_apply]
        have := congrArg (fun f : Equiv.Perm (Fin q) => f (y u)) hcomm
        simp only [Equiv.Perm.mul_apply] at this
        rw [this]; simp
      rw [← hP'v, ← hP'u, ← hPu, ← hPvm, hrhs, hy]
      have hv0' : (0 : Fin k) < v := hv0
      simp [step, hv0', Equiv.Perm.mul_apply]
    · intro h u v huv
      have hv0 : 0 < v.val := by omega
      have hu : u.val < m := by omega
      have hvm : v.val - 1 < m := by omega
      have hne := h u v huv
      intro hx
      apply hne
      have hP'v : P' v (y v) = cov.symm y v := rfl
      have hP'u : P' u (y u) = cov.symm y u := rfl
      have hPu : P' u = P ⟨u.val, hu⟩ := dif_pos hu
      have hPvm : P' ⟨v.val - 1, by omega⟩ = P ⟨v.val - 1, hvm⟩ := dif_pos hvm
      rw [← hP'v, ← hP'u, ← hPu, ← hPvm] at hx
      have hcomm : P' ⟨v.val - 1, by omega⟩ * P' u = P' u * P' ⟨v.val - 1, by omega⟩ := hP'_comm _ _
      have hrhs : ((P' u)⁻¹ * P' ⟨v.val - 1, by omega⟩) (P' u (y u)) = P' ⟨v.val - 1, by omega⟩ (y u) := by
        simp only [Equiv.Perm.mul_apply]
        have := congrArg (fun f : Equiv.Perm (Fin q) => f (y u)) hcomm
        simp only [Equiv.Perm.mul_apply] at this
        rw [this]; simp
      rw [hrhs] at hx
      have := congrArg (fun z => (P' v)⁻¹ z) hx
      have hv0' : (0 : Fin k) < v := hv0
      simpa [step, hv0', Equiv.Perm.mul_apply] using this
  have hrow_eq : rowGaugeDensity P (constantRowLaw (m := m) w)
      = ∑ y : Fin k → Fin q,
          if goodY y then ∏ i : Fin k, (if y i ∈ standardExceptional p then b else a) else 0 := by
    rw [rowGaugeDensity_constantRowLaw hm P w]
    symm
    refine Fintype.sum_equiv cov.symm _ _ fun y => ?_
    simp only [hgood_iff y]
    split_ifs with hg
    · apply Finset.prod_congr rfl; intro i _
      have hmem := hP'_presE i (y i)
      by_cases hyE : y i ∈ standardExceptional p
      · simp only [ite_eq_left hyE]; exact (hwE _ (hmem.mp hyE)).symm
      · simp only [ite_eq_right hyE]
        have hO : P' i (y i) ∈ standardOrdinary p := by
          simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact fun h => hyE (hmem.mpr h)
        exact (hwO _ hO).symm
    · rfl
  rw [hrow_eq]
  -- Identify `E` with `Fin 3` and `O` with `Fin (q - 3)`.
  obtain ⟨eE, heE_p, heE_pinv⟩ := exists_E_equiv_p3 hgood
  have hOcard : (standardOrdinary p).card = q - 3 := by
    have hEcard := standardExceptional_card hgood
    have hsub : standardExceptional p ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp [standardOrdinary]; omega
  let eO : Fin (q - 3) ≃ {x : Fin q // x ∈ standardOrdinary p} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hOcard])).symm
  let pO : Fin (q - 3) → Fin (q - 3) := fun x =>
    eO.symm ⟨p (eO x), by
      have hx : (eO x : Fin q) ∈ standardOrdinary p := (eO x).2
      simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx ((standardExceptional_preserved p (eO x)).mpr h)⟩
  have hpO_val : ∀ x : Fin (q - 3), (eO (pO x) : Fin q) = p (eO x) := fun x => by
    dsimp [pO]
    exact congrArg Subtype.val (eO.apply_symm_apply ⟨p (eO x), by
      have hx : (eO x : Fin q) ∈ standardOrdinary p := (eO x).2
      simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx ((standardExceptional_preserved p (eO x)).mpr h)⟩)
  have hpO_inv : Function.Involutive pO := fun x => by
    apply eO.injective; apply Subtype.ext
    rw [hpO_val, hpO_val]
    have := pow_two_fix_of_mem_standardOrdinary p (eO x).2
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  have hpO_free : ∀ x : Fin (q - 3), pO x ≠ x := fun x h => by
    have hv := congrArg (fun t => (eO t : Fin q)) h
    rw [hpO_val] at hv
    exact goodMatchingLaw_p_ne_self hgood (eO x) hv
  -- Group by `S = {i : Fin k | y i ∈ E}`.
  let supE : (Fin k → Fin q) → Finset (Fin k) := fun y =>
    Finset.univ.filter (fun i => y i ∈ standardExceptional p)
  rw [← Finset.sum_fiberwise_of_maps_to (g := supE) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ S : Finset (Fin k),
      (∑ y ∈ Finset.univ.filter (fun y => supE y = S),
          if goodY y then ∏ i : Fin k, (if y i ∈ standardExceptional p then b else a) else 0)
        = exWeight S.card * Pj (k - S.card) ((q : ℝ) - 3) * b ^ S.card * a ^ (k - S.card) := by
    intro S
    let τS : Fin S.card → Fin 3 → Fin 3 := fun r =>
      if step (S.orderEmbOfFin rfl r) = p then p3 else pc3
    have hτS : ∀ r, τS r = p3 ∨ τS r = pc3 := fun r => by
      dsimp [τS]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    let eS := S.orderIsoOfFin rfl
    let eSc := Sᶜ.orderIsoOfFin (card_compl_fin S)
    let goodE : (Fin S.card → Fin 3) → Prop := StepAvoid3 τS
    let goodO : (Fin (k - S.card) → Fin (q - 3)) → Prop := PAvoid pO
    let pack : (Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3)) → (Fin k → Fin q) :=
      fun ⟨zE, zO⟩ i =>
        if hi : i ∈ S then (eE (zE (eS.symm ⟨i, hi⟩)) : Fin q)
        else (eO (zO (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)) : Fin q)
    have hpack_supE : ∀ pEO, supE (pack pEO) = S := fun ⟨zE, zO⟩ => by
      ext i; simp only [supE, Finset.mem_filter, Finset.mem_univ, true_and, pack]
      by_cases hi : i ∈ S
      · simp [hi, (eE _).2]
      · simp [hi]
        have hO := (eO (zO (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩))).2
        exact (Finset.mem_sdiff.mp hO).2
    have hpack_good : ∀ zE zO, goodY (pack (zE, zO)) ↔ goodE zE ∧ goodO zO := by
      intro zE zO
      have hiff_E : ∀ (u v : Fin k) (hu : u ∈ S) (hv : v ∈ S),
          pack (zE, zO) v ≠ step v (pack (zE, zO) u)
            ↔ zE (eS.symm ⟨v, hv⟩) ≠ τS (eS.symm ⟨v, hv⟩) (zE (eS.symm ⟨u, hu⟩)) := by
        intro u v hu hv
        have heq_v : S.orderEmbOfFin rfl (eS.symm ⟨v, hv⟩) = v := by
          have := eS.apply_symm_apply ⟨v, hv⟩; exact congrArg Subtype.val this
        have hstep_eq : step v (eE (zE (eS.symm ⟨u, hu⟩)) : Fin q)
            = (eE (τS (eS.symm ⟨v, hv⟩) (zE (eS.symm ⟨u, hu⟩))) : Fin q) := by
          dsimp [τS]; rw [heq_v]
          rcases hstep_or v with hs | hs
          · simp only [hs, ite_true]; exact (heE_p _).symm
          · have hne : p⁻¹ ≠ p := fun h => by
              have h2 : (p ^ 2) (eE 0) = eE 0 := by
                have := congrArg (fun f : Equiv.Perm (Fin q) => f (eE 0)) h
                simp only [pow_two, Equiv.Perm.mul_apply]
                rw [← this]; simp
              exact (mem_standardExceptional_iff p (eE 0)).mp (eE 0).2 h2
            simp only [hs, ite_eq_right hne]; exact (heE_pinv _).symm
        simp only [pack, dif_pos hu, dif_pos hv, hstep_eq]
        constructor
        · intro hne heq; apply hne; rw [heq]
        · intro hne heq; apply hne; exact eE.injective (Subtype.ext heq)
      have hiff_O : ∀ (u v : Fin k) (hu : u ∉ S) (hv : v ∉ S),
          pack (zE, zO) v ≠ step v (pack (zE, zO) u)
            ↔ zO (eSc.symm ⟨v, Finset.mem_compl.mpr hv⟩) ≠ pO (zO (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩)) := by
        intro u v hu hv
        have huO : (eO (zO (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩)) : Fin q) ∈ standardOrdinary p :=
          (eO _).2
        have hstep_eq : step v (eO (zO (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩)) : Fin q)
            = (eO (pO (zO (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩))) : Fin q) := by
          rcases hstep_or v with hs | hs
          · simp [hs, pO]
          · simp [hs, pO, goodMatchingLaw_pinv_eq_p_on_O huO]
        simp only [pack, dif_neg hu, dif_neg hv, hstep_eq]
        constructor
        · intro hne heq; apply hne; rw [heq]
        · intro hne heq; apply hne; exact eO.injective (Subtype.ext heq)
      constructor
      · intro h
        refine ⟨fun r1 r2 hr => ?_, fun r1 r2 hr => ?_⟩
        · let u := (eS r1).1; let v := (eS r2).1
          have hu : u ∈ S := (eS r1).2; have hv : v ∈ S := (eS r2).2
          have huv : u.val < v.val := eS.strictMono hr
          have := (hiff_E u v hu hv).mp (h u v huv)
          simpa [u, v] using this
        · let u := (eSc r1).1; let v := (eSc r2).1
          have hu : u ∉ S := Finset.mem_compl.mp (eSc r1).2
          have hv : v ∉ S := Finset.mem_compl.mp (eSc r2).2
          have huv : u.val < v.val := eSc.strictMono hr
          have := (hiff_O u v hu hv).mp (h u v huv)
          simpa [u, v] using this
      · rintro ⟨hE, hO⟩ u v huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact (hiff_E u v hu hv).mpr (hE _ _ (eS.symm.strictMono (by exact huv)))
        · intro heq
          have h1 : pack (zE, zO) u ∈ standardExceptional p := by simp [pack, hu, (eE _).2]
          have h2 : step v (pack (zE, zO) u) ∈ standardExceptional p := by
            rcases hstep_or v with hs | hs
            · rw [hs]; exact (standardExceptional_preserved p _).mp h1
            · rw [hs]
              have hinv_p : p (p⁻¹ (pack (zE, zO) u)) = pack (zE, zO) u := p.apply_symm_apply _
              have hpres := (standardExceptional_preserved p (p⁻¹ (pack (zE, zO) u))).mpr
              rw [hinv_p] at hpres
              exact hpres h1
          rw [← heq] at h2
          simp only [pack, dif_neg hv] at h2
          exact (Finset.mem_sdiff.mp (eO _).2).2 h2
        · intro heq
          have h1 : pack (zE, zO) u ∈ standardOrdinary p := by simp [pack, hu, (eO _).2]
          have h2 : step v (pack (zE, zO) u) ∈ standardOrdinary p := by
            simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 ⊢
            rcases hstep_or v with hs | hs
            · rw [hs]; exact fun h => h1 ((standardExceptional_preserved p _).mpr h)
            · rw [hs]; exact fun h => h1 (by
                have := (standardExceptional_preserved p (p⁻¹ (pack (zE, zO) u))).mp h
                simpa using this)
          rw [← heq] at h2
          simp only [pack, dif_pos hv] at h2
          exact (Finset.mem_sdiff.mp h2).2 (eE _).2
        · exact (hiff_O u v hu hv).mpr (hO _ _ (eSc.symm.strictMono (by exact huv)))
    have hprod_eq : ∀ pEO, ∏ i : Fin k, (if pack pEO i ∈ standardExceptional p then b else a)
        = b ^ S.card * a ^ (k - S.card) := fun ⟨zE, zO⟩ => by
      have hsup : ∀ i, pack (zE, zO) i ∈ standardExceptional p ↔ i ∈ S := fun i => by
        have := Finset.ext_iff.mp (hpack_supE (zE, zO)) i
        simpa [supE] using this
      simp_rw [hsup]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
      have h1 : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by ext; simp
      have h2 : Finset.univ.filter (fun i : Fin k => i ∉ S) = Sᶜ := by ext; simp
      rw [h1, h2]
      have hp1 : ∏ i ∈ S, (if i ∈ S then b else a) = b ^ S.card := by
        rw [Finset.prod_congr rfl fun i hi => if_pos hi, Finset.prod_const]
      have hp2 : ∏ i ∈ Sᶜ, (if i ∈ S then b else a) = a ^ (k - S.card) := by
        rw [Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi),
          Finset.prod_const, card_compl_fin S]
      rw [hp1, hp2]
    have hsum_bij :
        (∑ y ∈ Finset.univ.filter (fun y => supE y = S),
            if goodY y then ∏ i : Fin k, (if y i ∈ standardExceptional p then b else a) else 0)
          = ∑ pEO : (Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3)),
              if goodE pEO.1 ∧ goodO pEO.2 then b ^ S.card * a ^ (k - S.card) else 0 := by
      symm
      refine Finset.sum_nbij pack ?_ ?_ ?_ ?_
      · intro pEO _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpack_supE pEO⟩
      · intro ⟨zE1, zO1⟩ _ ⟨zE2, zO2⟩ _ heq
        apply Prod.ext <;> funext r
        · have hmem := Finset.orderEmbOfFin_mem S rfl r
          have hi := congrFun heq (S.orderEmbOfFin rfl r)
          simp only [pack, dif_pos hmem] at hi
          have hidx : eS.symm ⟨S.orderEmbOfFin rfl r, hmem⟩ = r := eS.symm_apply_apply r
          rw [hidx] at hi; exact eE.injective (Subtype.ext hi)
        · have hmem := Finset.orderEmbOfFin_mem Sᶜ (card_compl_fin S) r
          have hnot := Finset.mem_compl.mp hmem
          have hi := congrFun heq (Sᶜ.orderEmbOfFin (card_compl_fin S) r)
          simp only [pack, dif_neg hnot] at hi
          have hidx : eSc.symm ⟨Sᶜ.orderEmbOfFin (card_compl_fin S) r, hmem⟩ = r :=
            eSc.symm_apply_apply r
          rw [hidx] at hi; exact eO.injective (Subtype.ext hi)
      · intro y hy
        have hsy : supE y = S := (Finset.mem_filter.mp hy).2
        have hmem_iff : ∀ i, y i ∈ standardExceptional p ↔ i ∈ S := fun i => by
          have := Finset.ext_iff.mp hsy i; simpa [supE] using this
        let zE : Fin S.card → Fin 3 := fun r =>
          eE.symm ⟨y (eS r).1, (hmem_iff (eS r).1).mpr (eS r).2⟩
        let zO : Fin (k - S.card) → Fin (q - 3) := fun r =>
          eO.symm ⟨y (eSc r).1, by
            simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact fun h => Finset.mem_compl.mp (eSc r).2 ((hmem_iff (eSc r).1).mp h)⟩
        refine ⟨(zE, zO), Finset.mem_univ _, funext fun i => ?_⟩
        by_cases hi : i ∈ S
        · simp only [pack, dif_pos hi, zE]
          have : (eS (eS.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
          simp [this]
        · simp only [pack, dif_neg hi, zO]
          have : (eSc (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i :=
            congrArg Subtype.val (eSc.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
          simp [this]
      · intro ⟨zE, zO⟩ _
        rw [hprod_eq (zE, zO)]
        by_cases h : goodE zE ∧ goodO zO
        · rw [ite_eq_left h, ite_eq_left ((hpack_good zE zO).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt (hpack_good zE zO).mp h)]
    rw [hsum_bij]
    have hcount_eq :
        (∑ pEO : (Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3)),
            if goodE pEO.1 ∧ goodO pEO.2 then (b ^ S.card * a ^ (k - S.card)) else 0)
          = ((Finset.univ.filter goodE).card : ℝ) * ((pAvoidWords pO (k - S.card)).card : ℝ)
              * b ^ S.card * a ^ (k - S.card) := by
      have hcard_prod : (∑ pEO : (Fin S.card → Fin 3) × (Fin (k - S.card) → Fin (q - 3)),
            if goodE pEO.1 ∧ goodO pEO.2 then (b ^ S.card * a ^ (k - S.card)) else 0)
          = (∑ zE : Fin S.card → Fin 3, if goodE zE then (1 : ℝ) else 0)
            * (∑ zO : Fin (k - S.card) → Fin (q - 3), if goodO zO then (1 : ℝ) else 0)
            * (b ^ S.card * a ^ (k - S.card)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro zE _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro zO _
        by_cases h1 : goodE zE <;> by_cases h2 : goodO zO <;> simp [h1, h2]
      rw [hcard_prod]
      have hc1 : (∑ zE : Fin S.card → Fin 3, if goodE zE then (1 : ℝ) else 0)
          = ((Finset.univ.filter goodE).card : ℝ) := by simp
      have hc2 : (∑ zO : Fin (k - S.card) → Fin (q - 3), if goodO zO then (1 : ℝ) else 0)
          = ((pAvoidWords pO (k - S.card)).card : ℝ) := by
        simp [pAvoidWords, goodO]
      rw [hc1, hc2]; ring
    rw [hcount_eq, card_stepAvoid3 S.card τS hτS]
    have hO_pj : ((pAvoidWords pO (k - S.card)).card : ℝ) = Pj (k - S.card) ((q : ℝ) - 3) := by
      have hle : 2 * (k - S.card) ≤ Fintype.card (Fin (q - 3)) := by
        simp only [Fintype.card_fin]; omega
      have hc := card_pAvoidWords_eq_Pj (γ := Fin (q - 3)) (p := pO) hpO_inv hpO_free hle
      have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub (by omega)
      simpa [hcast] using hc
    rw [hO_pj]
  rw [Finset.sum_congr rfl fun S _ => hfiber S]
  rw [sum_subsets_by_card k fun j =>
    exWeight j * Pj (k - j) ((q : ℝ) - 3) * b ^ j * a ^ (k - j)]
  apply Finset.sum_congr rfl; intro j _; ring

/-- Corollary: `rowGaugeDensity P (constantRowLaw (groupAverageVector w E))`
equals `Gk (m+1) q (b/a)` if `a > 0`, or `3(m+1)/3^(m+1)` if `a = 0`. -/
theorem rowGaugeDensity_constantRowLaw_groupAverage_le_Gk {m q : ℕ} (hm : 0 < m)
    (hq : 3 < q) (hkq : 2 * (m + 1) ≤ q - 3)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {w : Fin q → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    {xstar : ℝ} (hmax : IsOddMaximizer (m + 1) q xstar)
    (h3k : 3 * ((m + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (m + 1) ≤ Gk (m + 1) q 1) :
    rowGaugeDensity P (constantRowLaw (m := m)
      (groupAverageVector w (standardExceptional p))) ≤ Gk (m + 1) q xstar := by
  let E := standardExceptional p
  let O := standardOrdinary p
  have hEcard : E.card = 3 := standardExceptional_card hgood
  have hOcard : O.card = q - 3 := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ E)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hO_eq : O = Finset.univ \ E := rfl
    rw [hO_eq, h, hEcard]
  let b : ℝ := (∑ z ∈ E, w z) / 3
  let a : ℝ := (∑ z ∈ O, w z) / ((q - 3 : ℕ) : ℝ)
  have hb0 : 0 ≤ b := div_nonneg (Finset.sum_nonneg fun z _ => hw0 z) (by norm_num)
  have ha0 : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun z _ => hw0 z) (Nat.cast_nonneg _)
  have hqR : (3 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub hq.le
  have hsum : 3 * b + ((q : ℝ) - 3) * a = 1 := by
    have hne : ((q - 3 : ℕ) : ℝ) ≠ 0 := by rw [hcast]; linarith
    have hpart : (∑ z ∈ E, w z) + (∑ z ∈ O, w z) = 1 := by
      have := Finset.sum_sdiff (Finset.subset_univ E) (f := w)
      rw [add_comm] at this; exact this.trans hw1
    dsimp [b, a]; rw [← hcast]; field_simp [hne]; linarith
  have hd := rowGaugeDensity_constantRowLaw_groupValue hm hq hkq hgood hchain
    (groupAverageVector w E) a b
    (fun z hz => by rw [groupAverageVector_eq_of_mem hz, hEcard]; simp [b, E])
    (fun z hz => by
      have hn : z ∉ E := (Finset.mem_sdiff.mp hz).2
      rw [groupAverageVector_eq_of_not_mem hn]
      have hO_eq : Finset.univ \ E = O := rfl
      rw [hO_eq, hOcard])
  rw [hd]
  by_cases ha_pos : 0 < a
  · have heq_G : (∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * exWeight j * Pj (m + 1 - j) ((q : ℝ) - 3)
          * b ^ j * a ^ (m + 1 - j)) = Gk (m + 1) q (b / a) := by
      have hden : (q : ℝ) - 3 + 3 * (b / a) = 1 / a := by
        field_simp [ha_pos.ne']; linarith
      unfold Gk Wk
      rw [hden, div_eq_mul_inv, one_div, inv_pow, inv_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j hj
      have hjk : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [div_pow, show a ^ (m + 1) = a ^ j * a ^ (m + 1 - j) by
        rw [← pow_add, Nat.add_sub_cancel' hjk]]
      have h3b : (∑ z ∈ E, w z) = 3 * b := by dsimp [b]; ring
      rw [h3b, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero j (by norm_num : (3 : ℝ) ≠ 0))]
      have hcancel : a ^ j * (a⁻¹) ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ha_pos.ne', one_pow]
      rw [show (b / a) ^ j = b ^ j * (a⁻¹) ^ j from by rw [div_eq_mul_inv, mul_pow]]
      have hpow_eq : b ^ j = b ^ j * (a ^ j * (a⁻¹) ^ j) := by rw [hcancel, mul_one]
      conv_lhs => rw [hpow_eq]
      ring
    rw [heq_G]
    exact hmax.2 (b / a) (div_nonneg hb0 ha_pos.le)
  · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_pos) ha0
    have hb_eq : b = 1 / 3 := by rw [ha_eq] at hsum; linarith
    have heq0 : (∑ j ∈ Finset.range (m + 2),
        (Nat.choose (m + 1) j : ℝ) * exWeight j * Pj (m + 1 - j) ((q : ℝ) - 3)
          * b ^ j * a ^ (m + 1 - j))
        = 3 * ((m + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (m + 1) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp [hb_eq, exWeight, Pj, div_pow, mul_div_assoc]; ring
      · intro j hj hne
        have hjk : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpos : m + 1 - j ≠ 0 := by omega
        simp [ha_eq, zero_pow hpos]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [heq0]
    exact h3k.trans (hmax.2 1 zero_le_one)

/-! ### Section 3: `|Bk k q - Gk k q 1| = O_k(q⁻²)` -/

private lemma graphRank_eq_zero_of_empty' {k : ℕ} :
    graphRank (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))) = 0 := by
  have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have hadj := c.adj_getVert_succ (i := 0) (by omega)
    simp at hadj
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hA]
  simp

private lemma isBipartite_fromEdgeSet_singleton' {k : ℕ} {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin k)))).IsBipartite := by
  induction e using Sym2.ind with
  | mk u v =>
    have hne : u ≠ v := by simpa [allEdges] using he
    refine ⟨⟨fun x => if x = u then 0 else 1, ?_⟩⟩
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hsym : s(a, b) = s(u, v) := by simpa using hab.1
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne.symm]

private lemma graphRank_fromEdgeSet_singleton' {k : ℕ} {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    graphRank (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))) = 1 := by
  have hsub : ({e} : Finset (Sym2 (Fin k))) ⊆ allEdges k := Finset.singleton_subset_iff.mpr he
  have hnc : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).edgeSet.ncard = 1 := by
    rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub, Finset.card_singleton]
  have hA : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsAcyclic :=
    isAcyclic_of_edgeSet_ncard_le_two (by rw [hnc]; omega)
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, hnc]

private lemma two_le_graphRank_of_card_ge_two' {k : ℕ} {T : Finset (Sym2 (Fin k))}
    (hTsub : T ⊆ allEdges k) (hcard : 2 ≤ T.card) :
    2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  have hcard_eq : G.edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub
  by_cases hA : G.IsAcyclic
  · rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, hcard_eq]; exact hcard
  · obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
    have hlen3 := hc.three_le_length
    have := length_sub_one_le_graphRank_of_isCycle hc
    omega

private lemma rowGaugeBadProb_uniform_le_inv_pow_rank {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (P : Fin m → Equiv.Perm (Fin q)) (H : SimpleGraph (Fin (m + 1))) :
    0 ≤ rowGaugeBadProb P (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) H ∧
    rowGaugeBadProb P (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) H
      ≤ ((q : ℝ)⁻¹) ^ graphRank H := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let w : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  have hw0 : ∀ z, 0 ≤ w z := fun _ => inv_nonneg.mpr hqpos.le
  rw [rowGaugeBadProb_constantRowLaw_eq_prod_components hm P w H]
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  letI : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
  have hcomp_nn : ∀ c : H.ConnectedComponent, 0 ≤ componentBadProb P w H c := fun c => by
    unfold componentBadProb
    exact Finset.sum_nonneg fun a _ => by
      split_ifs <;> [exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr hqpos.le; exact le_rfl]
  have hcomp_le : ∀ c : H.ConnectedComponent,
      componentBadProb P w H c ≤ ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) := by
    intro c
    haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
    obtain ⟨T, hTle, hTtree⟩ := c.connected_toSimpleGraph.exists_isTree_le
    obtain ⟨r⟩ := (inferInstance : Nonempty c.supp)
    rw [componentBadProb_eq_treeBadSum P w H c]
    rw [treeBadSum_eq_restrictedRootSum (fun x : c.supp => (x : Fin (m + 1))) Subtype.val_injective P hTtree hTle r w]
    calc (∑ z ∈ extraEdgeRootSet (fun x : c.supp => (x : Fin (m + 1))) P hTtree r c.toSimpleGraph,
            ∏ v : c.supp, w ((rootPermOn (fun x : c.supp => (x : Fin (m + 1))) P hTtree r v) z))
        ≤ ∑ _z : Fin q, ∏ _v : c.supp, (q : ℝ)⁻¹ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr hqpos.le
      _ = (q : ℝ) * ((q : ℝ)⁻¹) ^ Fintype.card c.supp := by simp [Finset.prod_const, Finset.card_univ]
      _ = ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) := by
          have hcpos : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr inferInstance
          conv_lhs => rw [show Fintype.card c.supp = (Fintype.card c.supp - 1) + 1 by omega, pow_succ']
          field_simp [hqpos.ne']
  constructor
  · exact Finset.prod_nonneg fun c _ => hcomp_nn c
  · calc ∏ c : H.ConnectedComponent, componentBadProb P w H c
        ≤ ∏ c : H.ConnectedComponent, ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) := by
          have haux : ∀ S : Finset H.ConnectedComponent,
              ∏ c ∈ S, componentBadProb P w H c ≤ ∏ c ∈ S, ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | insert c S hc ih =>
              rw [Finset.prod_insert hc, Finset.prod_insert hc]
              exact mul_le_mul (hcomp_le c) ih (Finset.prod_nonneg fun x _ => hcomp_nn x) (by positivity)
          exact haux Finset.univ
      _ = ((q : ℝ)⁻¹) ^ (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = ((q : ℝ)⁻¹) ^ graphRank H := by
          congr 1
          have hsum := sum_component_card_supp_eq (m := m) (H := H)
          have hpos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card c.supp := fun c =>
            Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
          have htot : (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1))
              + Fintype.card H.ConnectedComponent
              = ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
            calc _ = ∑ c : H.ConnectedComponent, ((Fintype.card c.supp - 1) + 1) := by
                  rw [Finset.sum_add_distrib]; simp
              _ = _ := Finset.sum_congr rfl fun c _ => by have := hpos c; omega
          unfold graphRank
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
          omega

private lemma prod_one_sub_eq_sum_powerset' {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∏ e ∈ s, (1 - f e)) = ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, f e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro T1 h1 T2 h2 heq
        have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp h1 h)
        have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp h2 h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
      have hterm : ∑ T ∈ s.powerset, (-1 : ℝ) ^ (insert a T).card * ∏ e ∈ insert a T, f e
          = -f a * ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, f e := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ]
        ring
      rw [hterm]; ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

private lemma rowGaugeDensity_eq_ie_badProb {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ) :
    rowGaugeDensity P (constantRowLaw (m := m) w)
      = ∑ T ∈ (allEdges (m + 1)).powerset,
          (-1 : ℝ) ^ T.card *
            rowGaugeBadProb P (constantRowLaw (m := m) w)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) := by
  classical
  let k := m + 1
  let badEdge : (Fin k → Fin q) → Sym2 (Fin k) → Prop := fun a e =>
    ∃ i j : Fin k, ∃ h : i.val < j.val, e = s(i, j) ∧ a j = gaugePerm P i j h (a i)
  have hbad_eq : ∀ (T : Finset (Sym2 (Fin k))) (hT : T ⊆ allEdges k) (a : Fin k → Fin q),
      rowGaugeBadEvent P (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          (fun t : Fin k => fun _ : Fin m => a t)
        ↔ ∀ e ∈ T, badEdge a e := by
    intro T hT a
    constructor
    · intro h e he
      induction e using Sym2.ind with
      | mk u v =>
        have hne : u ≠ v := by simpa [allEdges] using hT he
        rcases lt_or_gt_of_ne hne with huv | hvu
        · have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj u v := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hne⟩
          exact ⟨u, v, huv, rfl, h u v huv hadj⟩
        · have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj v u := by
            rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [Sym2.eq_swap], hne.symm⟩
          exact ⟨v, u, hvu, Sym2.eq_swap, h v u hvu hadj⟩
    · intro h i j hij hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      obtain ⟨i', j', hi'j', heq, ha⟩ := h s(i, j) hadj.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact absurd (lt_trans hij hi'j') (lt_irrefl _)
  have hgood_eq : ∀ a : Fin k → Fin q,
      (if rowGaugeConstGood P a then (1 : ℝ) else 0)
        = ∏ e ∈ allEdges k, (1 - if badEdge a e then (1 : ℝ) else 0) := by
    intro a
    by_cases hg : rowGaugeConstGood P a
    · rw [if_pos hg]; symm; apply Finset.prod_eq_one; intro e he
      have hnot : ¬ badEdge a e := by
        rintro ⟨i, j, hij, rfl, ha⟩; exact hg i j hij ha
      simp [hnot]
    · rw [if_neg hg]
      have hex : ∃ i j : Fin k, ∃ h : i.val < j.val, a j = gaugePerm P i j h (a i) := by
        by_contra hn; apply hg; intro i j hij ha; exact hn ⟨i, j, hij, ha⟩
      obtain ⟨i, j, hij, ha⟩ := hex
      have hmem : s(i, j) ∈ allEdges k := by
        rw [mem_allEdges]; exact Fin.ne_of_lt hij
      have hb : badEdge a s(i, j) := ⟨i, j, hij, rfl, ha⟩
      exact (Finset.prod_eq_zero hmem (by simp [hb])).symm
  rw [rowGaugeDensity_constantRowLaw hm P w]
  calc (∑ a : Fin k → Fin q, if rowGaugeConstGood P a then ∏ j, w (a j) else 0)
      = ∑ a : Fin k → Fin q, (∏ j, w (a j)) *
          ∑ T ∈ (allEdges k).powerset,
            (-1 : ℝ) ^ T.card * ∏ e ∈ T, (if badEdge a e then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro a _
        rw [← prod_one_sub_eq_sum_powerset', ← hgood_eq a]
        split_ifs <;> ring
    _ = ∑ T ∈ (allEdges k).powerset, (-1 : ℝ) ^ T.card *
          ∑ a : Fin k → Fin q, (∏ j, w (a j)) * ∏ e ∈ T, (if badEdge a e then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_congr rfl; intro a _; ring
    _ = _ := by
        apply Finset.sum_congr rfl; intro T hT
        have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
        congr 1; rw [rowGaugeBadProb_constantRowLaw hm P w]
        apply Finset.sum_congr rfl; intro a _
        rw [hbad_eq T hTsub a]
        by_cases hall : ∀ e ∈ T, badEdge a e
        · rw [if_pos hall, Finset.prod_eq_one fun e he => if_pos (hall e he), mul_one]
        · rw [if_neg hall]
          push Not at hall; obtain ⟨e, he, hne⟩ := hall
          rw [Finset.prod_eq_zero he (if_neg hne), mul_zero]

def oddPerm_equiv (q : ℕ) : Equiv.Perm (OddColor q) where
  toFun := oddPerm q
  invFun := oddPermInv q
  left_inv := oddPermInv_left q
  right_inv := oddPermInv_right q

lemma Gk_one_eq_rowGaugeDensity {m q : ℕ} (hm : 0 < m)
    (hodd : Odd q) (hq : 2 * (m + 1) + 3 ≤ q) :
    let e : OddColor q ≃ Fin q := oddEquiv q (by omega)
    let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
    let P : Fin m → Equiv.Perm (Fin q) := fun s => p ^ s.val
    Gk (m + 1) q 1 = rowGaugeDensity P (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) := by
  classical
  intro e p P
  have hq3 : 3 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hwd := weightedDensity_oddLabelPalette_eq_Gk (k := m + 1) (q := q) hq3
    (even_sub_three_of_odd hodd hq3.le) (by omega) 1 zero_le_one
  rw [← hwd]
  unfold weightedDensity
  rw [rowGaugeDensity_constantRowLaw hm P (fun _ : Fin q => (q : ℝ)⁻¹)]
  have hw_unif : ∀ z : OddColor q, oddWeight q 1 z = (q : ℝ)⁻¹ := by
    intro z
    have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub hq3.le
    rcases z with z | z <;> simp [oddWeight, hqpos.ne'] <;> ring
  let fEquiv : (Fin (m + 1) → OddColor q) ≃ (Fin (m + 1) → Fin q) :=
    Equiv.arrowCongr (Equiv.refl _) e
  have hp_iter : ∀ n (z : OddColor q), (p ^ n) (e z) = e ((oddPerm q)^[n] z) := by
    intro n z; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [p, Equiv.permCongr_apply, oddPerm_equiv, Function.iterate_succ_apply']
  have hiff : ∀ a : Fin (m + 1) → Fin q,
      rowGaugeConstGood P a ↔ fEquiv.symm a ∈ (oddLabelPalette (m + 1) q hq3.le).allowed := by
    intro a
    rw [oddLabelPalette_allowed, mem_labelAllowed]
    constructor
    · intro h i j hij
      have hne := h i j hij
      have hfi : fEquiv.symm a i = e.symm (a i) := rfl
      have hfj : fEquiv.symm a j = e.symm (a j) := rfl
      rw [hfi, hfj]; intro heq; apply hne
      have h1 := congrArg (fun x => (p ^ i.val)⁻¹ x) heq
      have hleft : (p ^ i.val)⁻¹ (e ((oddPerm q)^[j.val - 1] (e.symm (a i))))
          = ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) (a i) := by
        rw [← hp_iter, e.apply_symm_apply]; rfl
      have hright : (p ^ i.val)⁻¹ (e ((oddPerm q)^[i.val] (e.symm (a j))))
          = a j := by
        rw [← hp_iter, e.apply_symm_apply]; simp
      rw [hleft, hright] at h1; exact h1.symm
    · intro h i j hij heq
      have hne := h i j hij
      have hfi : fEquiv.symm a i = e.symm (a i) := rfl
      have hfj : fEquiv.symm a j = e.symm (a j) := rfl
      rw [hfi, hfj] at hne; apply hne
      have h1 := congrArg (fun x => (p ^ i.val) x) heq
      have hl : (p ^ i.val) (a j) = e ((oddPerm q)^[i.val] (e.symm (a j))) := by
        rw [← hp_iter, e.apply_symm_apply]
      have hr : (p ^ i.val) (((p ^ i.val)⁻¹ * p ^ (j.val - 1)) (a i))
          = e ((oddPerm q)^[j.val - 1] (e.symm (a i))) := by
        rw [show (p ^ i.val) (((p ^ i.val)⁻¹ * p ^ (j.val - 1)) (a i)) = (p ^ (j.val - 1)) (a i) by
          simp [Equiv.Perm.mul_apply]]
        rw [← hp_iter, e.apply_symm_apply]
      exact hr.symm.trans (h1.symm.trans hl)
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij fEquiv.symm ?_ ?_ ?_ ?_
  · intro a ha; exact (hiff a).mp (Finset.mem_filter.mp ha).2
  · intro a1 _ a2 _ h; exact fEquiv.symm.injective h
  · intro c hc
    refine ⟨fEquiv c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (fEquiv c)).mpr ?_⟩,
      fEquiv.symm_apply_apply c⟩
    simpa using hc
  · intro a _
    simp only [hw_unif, wordWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Bridge 5b**: `|B_k(q) - G_k(q, 1)| ≤ 2^(k choose 2) * q⁻²`. -/
theorem abs_Bk_sub_Gk_one_le {k q : ℕ} (hk : 4 ≤ k) (hodd : Odd q) (hq : 2 * k + 3 ≤ q) :
    |Bk k q - Gk k q 1| ≤ (2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  have hq3 : 3 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  let w : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  let e : OddColor q ≃ Fin q := oddEquiv q hq3.le
  let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
  let P : Fin m → Equiv.Perm (Fin q) := fun s => p ^ s.val
  have hG1_eq : Gk (m + 1) q 1 = rowGaugeDensity P (constantRowLaw (m := m) w) :=
    Gk_one_eq_rowGaugeDensity hm hodd hq
  -- Now compare `Bk (m + 1) q` and `Gk (m + 1) q 1` term-by-term over `T ∈ (allEdges (m + 1)).powerset`.
  rw [show Bk (m + 1) q = bipPolynomial (m + 1) (q : ℝ)⁻¹ from bk_eq_bipPolynomial_of_pos hinv_pos]
  rw [hG1_eq, rowGaugeDensity_eq_ie_badProb hm P w]
  unfold bipPolynomial
  rw [← Finset.sum_sub_distrib]
  calc |∑ T ∈ (allEdges (m + 1)).powerset,
          ((if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))).IsBipartite then
              (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
            else 0)
            - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w)
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))|
      ≤ ∑ T ∈ (allEdges (m + 1)).powerset,
          |(if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))).IsBipartite then
              (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
            else 0)
            - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w)
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ (allEdges (m + 1)).powerset, ((q : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum; intro T hT
        have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp hT
        let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
        have hfact : (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
              - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H
            = (-1 : ℝ) ^ T.card * ((if H.IsBipartite then ((q : ℝ)⁻¹) ^ graphRank H else 0)
              - rowGaugeBadProb P (constantRowLaw (m := m) w) H) := by split_ifs <;> ring
        rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        by_cases hcard2 : 2 ≤ T.card
        · have hrank2 : 2 ≤ graphRank H := two_le_graphRank_of_card_ge_two' hTsub hcard2
          have hpow_le : ((q : ℝ)⁻¹) ^ graphRank H ≤ ((q : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_of_le_one hinv_pos.le hinv_le1 hrank2
          have hB0 : 0 ≤ (if H.IsBipartite then ((q : ℝ)⁻¹) ^ graphRank H else 0) := by
            split_ifs <;> [exact pow_nonneg hinv_pos.le _; exact le_rfl]
          have hB1 : (if H.IsBipartite then ((q : ℝ)⁻¹) ^ graphRank H else 0) ≤ ((q : ℝ)⁻¹) ^ 2 := by
            split_ifs <;> [exact hpow_le; exact sq_nonneg _]
          obtain ⟨hG0, hG1'⟩ := rowGaugeBadProb_uniform_le_inv_pow_rank hm (by omega) P H
          have hG1 : rowGaugeBadProb P (constantRowLaw (m := m) w) H ≤ ((q : ℝ)⁻¹) ^ 2 :=
            hG1'.trans hpow_le
          rw [abs_le]; constructor <;> linarith
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : T.card ≤ 1) with hc0 | hc1
          · have hTe : T = ∅ := Finset.card_eq_zero.mp hc0
            subst hTe
            have hbip : H.IsBipartite := ⟨⟨fun _ => 0, by intro a b h; simp [H] at h⟩⟩
            have hr0 : graphRank H = 0 := graphRank_eq_zero_of_empty'
            have hG1' : rowGaugeBadProb P (constantRowLaw (m := m) w) H = 1 := by
              rw [rowGaugeBadProb_constantRowLaw hm P w H]
              calc (∑ a : Fin (m + 1) → Fin q,
                      if rowGaugeBadEvent P H (fun j _ => a j) then ∏ j, (q : ℝ)⁻¹ else 0)
                  = ∑ _a : Fin (m + 1) → Fin q, ((q : ℝ)⁻¹) ^ (m + 1) := by
                    apply Finset.sum_congr rfl; intro a _
                    have hb : rowGaugeBadEvent P H (fun j _ => a j) := by
                      intro i j _ hadj; simp [H] at hadj
                    simp [hb]
                _ = (q : ℝ) ^ (m + 1) * ((q : ℝ)⁻¹) ^ (m + 1) := by
                    simp [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
                _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hqpos.ne', one_pow]
            rw [if_pos hbip, hr0, hG1']; simp
          · obtain ⟨e0, rfl⟩ := Finset.card_eq_one.mp hc1
            have he0 : e0 ∈ allEdges (m + 1) := hTsub (Finset.mem_singleton_self e0)
            have hbip : H.IsBipartite := by
              have hHeq0 : H = SimpleGraph.fromEdgeSet ({e0} : Set (Sym2 (Fin (m + 1)))) := by
                change SimpleGraph.fromEdgeSet (({e0} : Finset (Sym2 (Fin (m + 1)))) : Set (Sym2 (Fin (m + 1)))) = _
                rw [Finset.coe_singleton]
              rw [hHeq0]; exact isBipartite_fromEdgeSet_singleton' he0
            have hr1 : graphRank H = 1 := graphRank_fromEdgeSet_singleton' he0
            have hG1' : rowGaugeBadProb P (constantRowLaw (m := m) w) H = (q : ℝ)⁻¹ := by
              have hHeq0 : H = SimpleGraph.fromEdgeSet ({e0} : Set (Sym2 (Fin (m + 1)))) := by
                change SimpleGraph.fromEdgeSet (({e0} : Finset (Sym2 (Fin (m + 1)))) : Set (Sym2 (Fin (m + 1)))) = _
                rw [Finset.coe_singleton]
              have hw1 : ∑ z : Fin q, w z = 1 := by
                simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact mul_inv_cancel₀ hqpos.ne'
              have hsg : ∃ i j : Fin (m + 1), ∃ hij : i.val < j.val, H = singleEdgeGraph i j hij := by
                induction e0 using Sym2.ind with
                | mk u v =>
                  have hne : u ≠ v := by simpa [allEdges] using he0
                  rcases lt_or_gt_of_ne hne with huv | hvu
                  · refine ⟨u, v, huv, ?_⟩
                    ext x y; rw [hHeq0, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
                    simp only [singleEdgeGraph, Sym2.eq_iff]
                    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h.elim (fun ⟨rfl, rfl⟩ => hne) (fun ⟨rfl, rfl⟩ => hne.symm)⟩⟩
                  · refine ⟨v, u, hvu, ?_⟩
                    ext x y; rw [hHeq0, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
                    simp only [singleEdgeGraph, Sym2.eq_iff]
                    exact ⟨fun ⟨h, _⟩ => h.symm, fun h => ⟨h.symm, h.elim (fun ⟨rfl, rfl⟩ => hne.symm) (fun ⟨rfl, rfl⟩ => hne)⟩⟩
              obtain ⟨i, j, hij, hHeq⟩ := hsg
              rw [hHeq, rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb P i j hij w hw1]
              unfold singleEdgeBadProb
              simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hqpos.ne']
            rw [if_pos hbip, hr1, hG1']
            rw [pow_one, sub_self, abs_zero]
            exact sq_nonneg _
    _ = (2 : ℝ) ^ (Nat.choose (m + 1) 2) * ((q : ℝ)⁻¹) ^ 2 := by
        simp [Finset.card_powerset, card_allEdges]

theorem Bk_sub_Gk_one_le {k q : ℕ} (hk : 4 ≤ k) (hodd : Odd q) (hq : 2 * k + 3 ≤ q) :
    Bk k q ≤ Gk k q 1 + (2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 2 := by
  linarith [(abs_le.mp (abs_Bk_sub_Gk_one_le hk hodd hq)).2]

/-! ### Section 4: Sharp `O(q⁻⁴)` bound `Bk k q - Gk k q 1` -/

lemma oddPerm_goodMatchingLaw {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) :
    GoodMatchingLaw ((oddEquiv q hq).permCongr (oddPerm_equiv q))
      ((oddEquiv q hq).permCongr (oddPerm_equiv q))⁻¹ := by
  let e : OddColor q ≃ Fin q := oddEquiv q hq
  let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
  have heven : Even (q - 3) := even_sub_three_of_odd hodd hq
  let r : ℕ := (q - 3) / 2
  have h2r : 2 * r + 3 = q := by
    rcases heven with ⟨s, hs⟩; omega
  refine ⟨r, ?_, h2r, Or.inr rfl⟩
  let c3_o : Equiv.Perm (OddColor q) :=
    { toFun := Sum.map pc3 id
      invFun := Sum.map p3 id
      left_inv := fun x => by rcases x with x | y <;> simp [p3_pc3]
      right_inv := fun x => by rcases x with x | y <;> simp [pc3_p3] }
  let c3 : Equiv.Perm (Fin q) := e.permCongr c3_o
  let sw : Fin r → Equiv.Perm (Fin q) := fun t =>
    Equiv.swap (e (Sum.inr ⟨t.val, by omega⟩)) (e (Sum.inr (Fin.rev ⟨t.val, by omega⟩)))
  have hsw_ne : ∀ t : Fin r,
      e (Sum.inr ⟨t.val, by omega⟩) ≠ e (Sum.inr (Fin.rev ⟨t.val, by omega⟩)) := by
    intro t h
    have hv := congrArg Fin.val (Sum.inr.inj (e.injective h))
    simp [Fin.rev] at hv; omega
  have hsw_disj : ∀ s t : Fin r, s ≠ t → (sw s).Disjoint (sw t) := by
    intro s t hst x
    by_cases hs : sw s x = x
    · exact Or.inl hs
    · right
      have hx : x = e (Sum.inr ⟨s.val, by omega⟩) ∨ x = e (Sum.inr (Fin.rev ⟨s.val, by omega⟩)) := by
        by_contra hn; push Not at hn
        exact hs (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
      have hne1 : x ≠ e (Sum.inr ⟨t.val, by omega⟩) := by
        rcases hx with rfl | rfl
        · intro h; exact hst (Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj (e.injective h))))
        · intro h; have hv := congrArg Fin.val (Sum.inr.inj (e.injective h)); simp [Fin.rev] at hv; omega
      have hne2 : x ≠ e (Sum.inr (Fin.rev ⟨t.val, by omega⟩)) := by
        rcases hx with rfl | rfl
        · intro h; have hv := congrArg Fin.val (Sum.inr.inj (e.injective h)); simp [Fin.rev] at hv; omega
        · intro h; have hv := congrArg Fin.val (Sum.inr.inj (e.injective h)); simp [Fin.rev] at hv
          exact hst (Fin.ext (by omega))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  let prodSw : Finset (Fin r) → Equiv.Perm (Fin q) := fun S =>
    S.noncommProd sw (fun s _ t _ h => (hsw_disj s t h).commute)
  have hprod_empty : prodSw ∅ = 1 := Finset.noncommProd_empty _ _
  have hprod_ct : ∀ S : Finset (Fin r), (prodSw S).cycleType = Multiset.replicate S.card 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [hprod_empty]
      simp
    | insert a S ha ih =>
      have hdisj_a : (sw a).Disjoint (prodSw S) := by
        intro x
        by_cases hs : sw a x = x
        · exact Or.inl hs
        · right
          suffices ∀ T : Finset (Fin r), a ∉ T → prodSw T x = x from this S ha
          intro T hT
          induction T using Finset.induction_on with
          | empty =>
            rw [hprod_empty]
            rfl
          | insert b T hb ihT =>
            have hab : a ≠ b := fun h => hT (h ▸ Finset.mem_insert_self b T)
            have haT : a ∉ T := fun h => hT (Finset.mem_insert_of_mem h)
            have heq : prodSw (insert b T) = sw b * prodSw T :=
              Finset.noncommProd_insert_of_notMem _ _ _ _ hb
            rw [heq, Equiv.Perm.mul_apply, ihT haT]
            rcases hsw_disj a b hab x with h | h
            · exact absurd h hs
            · exact h
      have heq : prodSw (insert a S) = sw a * prodSw S :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha
      have hsw_ct : (sw a).cycleType = {2} := by
        rw [(Equiv.Perm.isCycle_swap (hsw_ne a)).cycleType]
        have : (sw a).supportFinset = {e (Sum.inr ⟨a.val, by omega⟩), e (Sum.inr (Fin.rev ⟨a.val, by omega⟩))} := by
          ext y; simp [Equiv.Perm.mem_supportFinset_iff, sw, Equiv.swap_apply_ne_self_iff, hsw_ne a]
        rw [this, Finset.card_pair (hsw_ne a)]
      rw [heq, hdisj_a.cycleType_mul, ih, hsw_ct, Finset.card_insert_of_notMem ha, Multiset.replicate_succ]
      rw [← Multiset.singleton_add, add_comm]
  have hc3_isCycle : c3.IsCycle := by
    refine ⟨e (Sum.inl 0), ?_, fun y hy => ?_⟩
    · intro h; have := e.injective (by simpa [c3, Equiv.permCongr_apply] using h); simp [c3_o, pc3] at this
    · rcases hx : e.symm y with a | b
      · have hy' : y = e (Sum.inl a) := by rw [← hx, e.apply_symm_apply]
        subst hy'
        fin_cases a
        · exact ⟨0, by simp⟩
        · exact ⟨2, by simp [c3, Equiv.permCongr_apply, c3_o, pc3, zpow_ofNat, pow_two, Equiv.Perm.mul_apply]⟩
        · exact ⟨1, by simp [c3, Equiv.permCongr_apply, c3_o, pc3]⟩
      · exfalso; apply hy
        have hy' : y = e (Sum.inr b) := by rw [← hx, e.apply_symm_apply]
        subst hy'; simp [c3, Equiv.permCongr_apply, c3_o]
  have hc3_ct : c3.cycleType = {3} := by
    rw [hc3_isCycle.cycleType]
    have hcard : c3.supportFinset.card = 3 := by
      have : c3.supportFinset = {e (Sum.inl 0), e (Sum.inl 1), e (Sum.inl 2)} := by
        ext x; rcases hx : e.symm x with a | b
        · have hx' : x = e (Sum.inl a) := by rw [← hx, e.apply_symm_apply]
          subst hx'; fin_cases a <;> simp [Equiv.Perm.mem_supportFinset_iff, c3, Equiv.permCongr_apply, c3_o, pc3]
        · have hx' : x = e (Sum.inr b) := by rw [← hx, e.apply_symm_apply]
          subst hx'; simp [Equiv.Perm.mem_supportFinset_iff, c3, Equiv.permCongr_apply, c3_o]
      rw [this]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [e.injective.eq_iff]
      · simp [e.injective.eq_iff]
    rw [hcard]
  have hprod_fix_inl : ∀ (T : Finset (Fin r)) (a : Fin 3), prodSw T (e (Sum.inl a)) = e (Sum.inl a) := by
    intro T a; induction T using Finset.induction_on with
    | empty =>
      rw [hprod_empty]
      rfl
    | insert t T ht ihT =>
      have heq : prodSw (insert t T) = sw t * prodSw T :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ ht
      rw [heq, Equiv.Perm.mul_apply, ihT]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [e.injective.eq_iff]) (by simp [e.injective.eq_iff])
  have hdisj_all : c3.Disjoint (prodSw Finset.univ) := by
    intro x
    rcases hx : e.symm x with a | b
    · right; rw [show x = e (Sum.inl a) by rw [← hx, e.apply_symm_apply]]; exact hprod_fix_inl _ a
    · left; rw [show x = e (Sum.inr b) by rw [← hx, e.apply_symm_apply]]; simp [c3, Equiv.permCongr_apply, c3_o]
  have hprod_eq : p = c3 * prodSw Finset.univ := by
    ext x
    rcases hx : e.symm x with a | b
    · rw [show x = e (Sum.inl a) by rw [← hx, e.apply_symm_apply]]
      simp [p, c3, Equiv.permCongr_apply, c3_o, oddPerm_equiv, hprod_fix_inl]
    · rw [show x = e (Sum.inr b) by rw [← hx, e.apply_symm_apply]]
      let t0 : Fin r := ⟨if b.val < r then b.val else q - 4 - b.val, by
        have hb := b.isLt; split_ifs <;> omega⟩
      have hsw_b : sw t0 (e (Sum.inr b)) = e (Sum.inr (Fin.rev b)) := by
        dsimp [sw, t0]
        by_cases hlt : b.val < r
        · simp only [if_pos hlt]
          have h1 : (⟨b.val, by omega⟩ : Fin (q - 3)) = b := Fin.ext rfl
          rw [h1, Equiv.swap_apply_left]
        · simp only [if_neg hlt]
          have h1 : Fin.rev (⟨q - 4 - b.val, by omega⟩ : Fin (q - 3)) = b := by
            apply Fin.ext; simp [Fin.rev]; omega
          have h2 : (⟨q - 4 - b.val, by omega⟩ : Fin (q - 3)) = Fin.rev b := by
            apply Fin.ext; simp [Fin.rev]; omega
          rw [h1, h2, Equiv.swap_apply_right]
      have hrest : prodSw (Finset.univ.erase t0) (e (Sum.inr b)) = e (Sum.inr b) := by
        suffices ∀ T : Finset (Fin r), t0 ∉ T → prodSw T (e (Sum.inr b)) = e (Sum.inr b) from
          this (Finset.univ.erase t0) (Finset.notMem_erase t0 Finset.univ)
        intro T hT; induction T using Finset.induction_on with
        | empty =>
          rw [hprod_empty]
          rfl
        | insert t T ht ihT =>
          have hne : t ≠ t0 := fun h => hT (h ▸ Finset.mem_insert_self t T)
          have hT' : t0 ∉ T := fun h => hT (Finset.mem_insert_of_mem h)
          have heq : prodSw (insert t T) = sw t * prodSw T :=
            Finset.noncommProd_insert_of_notMem _ _ _ _ ht
          rw [heq, Equiv.Perm.mul_apply, ihT hT']
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; have hv := congrArg Fin.val (Sum.inr.inj (e.injective h)); apply hne; apply Fin.ext
            have hb := b.isLt; dsimp [t0]; split_ifs <;> simp only [Fin.val_mk] at * <;> omega
          · intro h; have hv := congrArg Fin.val (Sum.inr.inj (e.injective h)); simp [Fin.rev] at hv
            have hb := b.isLt; apply hne; apply Fin.ext; dsimp [t0]; split_ifs <;> simp only [Fin.val_mk] at * <;> omega
      have hsplit : prodSw Finset.univ = sw t0 * prodSw (Finset.univ.erase t0) := by
        have h := Finset.noncommProd_insert_of_notMem (Finset.univ.erase t0) t0 sw
          (fun s _ t _ hne => (hsw_disj s t hne).commute) (Finset.notMem_erase t0 Finset.univ)
        simp only [Finset.insert_erase (Finset.mem_univ t0)] at h
        exact h
      simp [p, c3, Equiv.permCongr_apply, c3_o, oddPerm_equiv, Equiv.Perm.mul_apply, hsplit, hrest, hsw_b]
  change p.cycleType = Multiset.replicate r 2 + {3}
  rw [hprod_eq, hdisj_all.cycleType_mul, hc3_ct, hprod_ct]
  simp [Multiset.add_comm]

private lemma isBipartite_of_isAcyclic' {V : Type} [Fintype V] {H : SimpleGraph V}
    (hA : H.IsAcyclic) : H.IsBipartite := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  have hex_root : ∀ c : H.ConnectedComponent, ∃ v : V, v ∈ c.supp := fun c =>
    let x := Classical.choice c.connected_toSimpleGraph.nonempty
    ⟨x.1, x.2⟩
  choose root hroot using hex_root
  let col : V → Fin 2 := fun v =>
    let c := H.connectedComponentMk v
    let hT : c.toSimpleGraph.IsTree := hA.isTree_connectedComponent c
    let len := (rootPathOn hT (⟨root c, hroot c⟩ : c.supp) (⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl⟩ : c.supp)).length
    ⟨len % 2, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv heq
  have hsame : H.connectedComponentMk u = H.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  let c := H.connectedComponentMk u
  have hu : u ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mpr rfl
  have hv : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr hsame.symm
  let hT : c.toSimpleGraph.IsTree := hA.isTree_connectedComponent c
  let p_u := rootPathOn hT ⟨root c, hroot c⟩ ⟨u, hu⟩
  let p_v := rootPathOn hT ⟨root c, hroot c⟩ ⟨v, hv⟩
  have hlen : p_u.length % 2 ≠ p_v.length % 2 := by
    have hadj_c : c.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    have huniq := hT.existsUnique_path ⟨root c, hroot c⟩ ⟨v, hv⟩
    by_cases hmem : (⟨v, hv⟩ : c.supp) ∈ p_u.support
    · have h1 : (p_u.takeUntil ⟨v, hv⟩ hmem).IsPath :=
        (rootPathOn_isPath hT _ _).takeUntil hmem
      have hv_eq : p_u.takeUntil ⟨v, hv⟩ hmem = p_v :=
        huniq.unique h1 (rootPathOn_isPath hT _ _)
      have hdrop : (p_u.dropUntil ⟨v, hv⟩ hmem).IsPath :=
        (rootPathOn_isPath hT _ _).dropUntil hmem
      have hlen_d : (p_u.dropUntil ⟨v, hv⟩ hmem).length = 1 := by
        have h2 : (p_u.dropUntil ⟨v, hv⟩ hmem) = SimpleGraph.Walk.cons hadj_c.symm .nil := by
          have hu' := hT.existsUnique_path ⟨v, hv⟩ ⟨u, hu⟩
          exact hu'.unique hdrop (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_c.ne.symm]))
        rw [h2]; simp
      have hsplit := congrArg SimpleGraph.Walk.length (p_u.take_spec hmem)
      rw [SimpleGraph.Walk.length_append, hv_eq, hlen_d] at hsplit
      omega
    · have hpath : (p_u.concat hadj_c).IsPath :=
        (rootPathOn_isPath hT _ _).concat hmem hadj_c
      have hv_eq : p_v = p_u.concat hadj_c :=
        huniq.unique (rootPathOn_isPath hT _ _) hpath
      rw [hv_eq, SimpleGraph.Walk.length_concat]
      omega
  have hcol_eq : ∀ (c' : H.ConnectedComponent) (hc' : c' = c) (x : V) (hx : x ∈ c'.supp),
      (rootPathOn (hA.isTree_connectedComponent c') ⟨root c', hroot c'⟩ ⟨x, hx⟩).length % 2
        = (rootPathOn hT ⟨root c, hroot c⟩ ⟨x, hc' ▸ hx⟩).length % 2 := by
    rintro _ rfl x hx; rfl
  have hval : (col u).val = (col v).val := congrArg Fin.val heq
  have hv_val : (col v).val = p_v.length % 2 :=
    hcol_eq (H.connectedComponentMk v) hsame.symm v ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl)
  exact hlen (by rw [← hv_val]; exact hval)

private lemma card_edges_le_of_triangleFree_le_four {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hcard : Fintype.card V ≤ 4)
    (hTF : ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) :
    H.edgeSet.ncard ≤ if Fintype.card V = 4 then 4 else Fintype.card V - 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
  have hnc_eq : G.edgeSet.ncard = H.edgeSet.ncard := by
    have : G.edgeSet = (Sym2.map e) '' H.edgeSet := by
      ext x; induction x using Sym2.ind with
      | mk a b =>
        simp only [G, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Set.mem_image]
        constructor
        · rintro ⟨u, v, huv, hu, hv⟩
          exact ⟨s(u, v), huv, by change s(e u, e v) = s(a, b); rw [Sym2.eq_iff]; exact Or.inl ⟨hu, hv⟩⟩
        · rintro ⟨y, hy, hyx⟩
          induction y using Sym2.ind with
          | mk u v =>
            change s(e u, e v) = s(a, b) at hyx
            rw [Sym2.eq_iff] at hyx
            rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨u, v, hy, rfl, rfl⟩
            · exact ⟨v, u, hy.symm, rfl, rfl⟩
    rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  rw [← hnc_eq]
  have hTFG : ∀ a b c : Fin (Fintype.card V), ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
    intro a b c ⟨h1, h2, h3⟩
    have h1' : H.Adj (e.symm a) (e.symm b) := by
      rw [SimpleGraph.map_adj] at h1
      rcases h1 with ⟨u, v, huv, hu, hv⟩
      have hu' : e.symm a = u := by simpa using congrArg e.symm hu.symm
      have hv' : e.symm b = v := by simpa using congrArg e.symm hv.symm
      rwa [hu', hv']
    have h2' : H.Adj (e.symm b) (e.symm c) := by
      rw [SimpleGraph.map_adj] at h2
      rcases h2 with ⟨u, v, huv, hu, hv⟩
      have hu' : e.symm b = u := by simpa using congrArg e.symm hu.symm
      have hv' : e.symm c = v := by simpa using congrArg e.symm hv.symm
      rwa [hu', hv']
    have h3' : H.Adj (e.symm a) (e.symm c) := by
      rw [SimpleGraph.map_adj] at h3
      rcases h3 with ⟨u, v, huv, hu, hv⟩
      have hu' : e.symm a = u := by simpa using congrArg e.symm hu.symm
      have hv' : e.symm c = v := by simpa using congrArg e.symm hv.symm
      rwa [hu', hv']
    exact hTF _ _ _ ⟨h1', h2', h3'⟩
  suffices ∀ (n : ℕ) (hn : Fintype.card V = n),
      G.edgeSet.ncard ≤ if n = 4 then 4 else n - 1 from this (Fintype.card V) rfl
  intro n hn
  have hle_all : G.edgeSet.ncard ≤ Nat.choose n 2 := by
    rw [← hn, ← card_allEdges (Fintype.card V), ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard
    · intro x hx
      induction x using Sym2.ind with
      | mk a b =>
        rw [SimpleGraph.mem_edgeSet] at hx
        simpa [allEdges] using hx.ne
    · exact (allEdges (Fintype.card V)).finite_toSet
  match n with
  | 0 =>
    have h0 : G.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero (by simpa [Nat.choose] using hle_all)
    simp [h0]
  | 1 =>
    have h0 : G.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero (by simpa [Nat.choose] using hle_all)
    simp [h0]
  | 2 =>
    have h1 : G.edgeSet.ncard ≤ 1 := by simpa [Nat.choose] using hle_all
    simp [h1]
  | n + 5 => omega
  | 3 =>
    simp only [Nat.reduceEqDiff, ite_false]
    by_contra h
    have h3 : G.edgeSet.ncard = 3 := by simp [Nat.choose] at hle_all; omega
    let G3 : SimpleGraph (Fin 3) := G.map (finCongr hn).toEmbedding
    have hnc3 : G3.edgeSet.ncard = 3 := by
      have : G3.edgeSet = (Sym2.map (finCongr hn)) '' G.edgeSet := by
        ext x; induction x using Sym2.ind with
        | mk a b =>
          simp only [G3, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Set.mem_image]
          exact ⟨fun ⟨u, v, huv, hu, hv⟩ => ⟨s(u, v), huv, by change s(finCongr hn u, finCongr hn v) = s(a, b); rw [Sym2.eq_iff]; exact Or.inl ⟨hu, hv⟩⟩,
                 fun ⟨y, hy, hyx⟩ => by induction y using Sym2.ind with | mk u v =>
                   change s(finCongr hn u, finCongr hn v) = s(a, b) at hyx; rw [Sym2.eq_iff] at hyx
                   exact hyx.elim (fun ⟨rfl, rfl⟩ => ⟨u, v, hy, rfl, rfl⟩) (fun ⟨rfl, rfl⟩ => ⟨v, u, hy.symm, rfl, rfl⟩)⟩
      rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective (finCongr hn).injective), h3]
    have hall : G3.edgeSet = (allEdges 3 : Set (Sym2 (Fin 3))) := by
      apply Set.eq_of_subset_of_ncard_le
      · intro x hx; induction x using Sym2.ind with
        | mk a b => exact mem_allEdges.mpr (G3.ne_of_adj (by simpa [SimpleGraph.mem_edgeSet] using hx))
      · rw [Set.ncard_coe_finset, card_allEdges]; simp [Nat.choose, hnc3]
      · exact (allEdges 3).finite_toSet
    have h01 : G3.Adj 0 1 := by rw [← SimpleGraph.mem_edgeSet, hall]; simp [allEdges]
    have h12 : G3.Adj 1 2 := by rw [← SimpleGraph.mem_edgeSet, hall]; simp [allEdges]
    have h02 : G3.Adj 0 2 := by rw [← SimpleGraph.mem_edgeSet, hall]; simp [allEdges]
    rw [SimpleGraph.map_adj] at h01 h12 h02
    rcases h01 with ⟨u0, u1, h01', hu0, hu1⟩
    rcases h12 with ⟨v1, v2, h12', hv1, hv2⟩
    rcases h02 with ⟨w0, w2, h02', hw0, hw2⟩
    have : u1 = v1 := (finCongr hn).injective (hu1.trans hv1.symm); subst this
    have : u0 = w0 := (finCongr hn).injective (hu0.trans hw0.symm); subst this
    have : v2 = w2 := (finCongr hn).injective (hv2.trans hw2.symm); subst this
    exact hTFG u0 u1 v2 ⟨h01', h12', h02'⟩
  | 4 =>
    simp only [ite_true]
    by_contra h
    have hge5 : 5 ≤ G.edgeSet.ncard := by omega
    let G4 : SimpleGraph (Fin 4) := G.map (finCongr hn).toEmbedding
    have hnc4 : 5 ≤ G4.edgeSet.ncard := by
      have : G4.edgeSet = (Sym2.map (finCongr hn)) '' G.edgeSet := by
        ext x; induction x using Sym2.ind with
        | mk a b =>
          simp only [G4, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Set.mem_image]
          exact ⟨fun ⟨u, v, huv, hu, hv⟩ => ⟨s(u, v), huv, by change s(finCongr hn u, finCongr hn v) = s(a, b); rw [Sym2.eq_iff]; exact Or.inl ⟨hu, hv⟩⟩,
                 fun ⟨y, hy, hyx⟩ => by induction y using Sym2.ind with | mk u v =>
                   change s(finCongr hn u, finCongr hn v) = s(a, b) at hyx; rw [Sym2.eq_iff] at hyx
                   exact hyx.elim (fun ⟨rfl, rfl⟩ => ⟨u, v, hy, rfl, rfl⟩) (fun ⟨rfl, rfl⟩ => ⟨v, u, hy.symm, rfl, rfl⟩)⟩
      rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective (finCongr hn).injective)]
      exact hge5
    have hsub : G4.edgeSet.toFinset ⊆ allEdges 4 := by
      intro x hx; rw [Set.mem_toFinset] at hx
      induction x using Sym2.ind with
      | mk a b => exact mem_allEdges.mpr (G4.ne_of_adj (by simpa [SimpleGraph.mem_edgeSet] using hx))
    have hdiff_le : (allEdges 4 \ G4.edgeSet.toFinset).card ≤ 1 := by
      have hc := Finset.card_sdiff_of_subset hsub
      rw [card_allEdges, show Nat.choose 4 2 = 6 by decide] at hc
      have hcard_eq : G4.edgeSet.toFinset.card = G4.edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card']
      omega
    have hex_tri : ∃ a b c : Fin 4, G4.Adj a b ∧ G4.Adj b c ∧ G4.Adj a c := by
      have hbad : ∀ e0 : Sym2 (Fin 4),
          (∀ x ∈ allEdges 4, x ≠ e0 → x ∈ G4.edgeSet.toFinset) →
          ∃ a b c : Fin 4, G4.Adj a b ∧ G4.Adj b c ∧ G4.Adj a c := by
        intro e0 he0
        have hadj_of : ∀ a b : Fin 4, a ≠ b → s(a, b) ≠ e0 → G4.Adj a b := fun a b hne hne0 => by
          have := he0 s(a, b) (by simpa [allEdges] using hne) hne0
          rw [Set.mem_toFinset, SimpleGraph.mem_edgeSet] at this; exact this
        induction e0 using Sym2.ind with
        | mk u v =>
          let rest := (Finset.univ : Finset (Fin 4)).filter (fun w => w ≠ u ∧ w ≠ v)
          have hrc : 2 ≤ rest.card := by
            have hsub2 : ({u, v} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have : rest = Finset.univ \ {u, v} := by ext w; simp [rest]
            rw [this, Finset.card_sdiff_of_subset hsub2, Finset.card_univ, Fintype.card_fin]
            have := Finset.card_le_two (a := u) (b := v); omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < rest.card)
          have hxu : x ≠ u := (Finset.mem_filter.mp hx).2.1
          have hxv : x ≠ v := (Finset.mem_filter.mp hx).2.2
          have hyu : y ≠ u := (Finset.mem_filter.mp hy).2.1
          have hyv : y ≠ v := (Finset.mem_filter.mp hy).2.2
          refine ⟨u, x, y, ?_, ?_, ?_⟩
          · exact hadj_of u x hxu.symm (by simp [Sym2.eq_iff, hxv, hxu])
          · exact hadj_of x y hxy (by simp [Sym2.eq_iff, hxu, hxv, hyu, hyv])
          · exact hadj_of u y hyu.symm (by simp [Sym2.eq_iff, hyv, hyu])
      by_cases h0 : (allEdges 4 \ G4.edgeSet.toFinset).card = 0
      · have heq := Finset.card_eq_zero.mp h0
        exact hbad s(0, 1) fun x hx _ => by
          by_contra hn; have := Finset.mem_sdiff.mpr ⟨hx, hn⟩; simp [heq] at this
      · obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp (by omega : (allEdges 4 \ G4.edgeSet.toFinset).card = 1)
        exact hbad e0 fun x hx hne => by
          by_contra hn; have := Finset.mem_sdiff.mpr ⟨hx, hn⟩
          rw [he0, Finset.mem_singleton] at this; exact hne this
    obtain ⟨a, b, c, h01, h12, h02⟩ := hex_tri
    rw [SimpleGraph.map_adj] at h01 h12 h02
    rcases h01 with ⟨u0, u1, h01', hu0, hu1⟩
    rcases h12 with ⟨v1, v2, h12', hv1, hv2⟩
    rcases h02 with ⟨w0, w2, h02', hw0, hw2⟩
    have : u1 = v1 := (finCongr hn).injective (hu1.trans hv1.symm); subst this
    have : u0 = w0 := (finCongr hn).injective (hu0.trans hw0.symm); subst this
    have : v2 = w2 := (finCongr hn).injective (hv2.trans hw2.symm); subst this
    exact hTFG u0 u1 v2 ⟨h01', h12', h02'⟩

private lemma four_le_graphRank_of_triangleFree_card_ge_five {k : ℕ}
    {T : Finset (Sym2 (Fin k))} (hTsub : T ⊆ allEdges k) (hcard5 : 5 ≤ T.card)
    (hTF : ∀ a b c : Fin k, ¬ ((SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj a b
      ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj b c
      ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj a c)) :
    4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
  classical
  let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  letI : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
  by_contra hlt
  have hrk3 : graphRank H ≤ 3 := by
    have hdef : graphRank H = graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := rfl
    omega
  have hsum_comp : ∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1) = graphRank H := by
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; have : k = 0 := by omega
      subst this
      have hTempty : T = ∅ := Finset.subset_empty.mp (by simpa [allEdges] using hTsub)
      rw [hTempty] at hcard5; simp at hcard5
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hsum := sum_component_card_supp_eq (m := m0) (H := H)
    have hpos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card c.supp := fun c =>
      Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
    have htot : (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1)) + Fintype.card H.ConnectedComponent
        = ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
      calc _ = ∑ c : H.ConnectedComponent, ((Fintype.card c.supp - 1) + 1) := by
            rw [Finset.sum_add_distrib]; simp
        _ = _ := Finset.sum_congr rfl fun c _ => by have := hpos c; omega
    unfold graphRank
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hc_le4 : ∀ c : H.ConnectedComponent, Fintype.card c.supp ≤ 4 := fun c => by
    have hsingle := Finset.single_le_sum (f := fun c' : H.ConnectedComponent => Fintype.card c'.supp - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hedge_sum : T.card = ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard := by
    have hT_eq : T.card = H.edgeSet.ncard := (edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub).symm
    rw [hT_eq]
    have hdisj : ∀ c1 c2 : H.ConnectedComponent, c1 ≠ c2 →
        Disjoint ((Sym2.map Subtype.val) '' c1.toSimpleGraph.edgeSet)
                 ((Sym2.map Subtype.val) '' c2.toSimpleGraph.edgeSet) := by
      intro c1 c2 hne; rw [Set.disjoint_left]
      rintro x ⟨e1, he1, rfl⟩ ⟨e2, he2, h12⟩
      induction e1 using Sym2.ind with
      | mk u1 v1 =>
        induction e2 using Sym2.ind with
        | mk u2 v2 =>
          change s(u2.1, v2.1) = s(u1.1, v1.1) at h12
          rw [Sym2.eq_iff] at h12
          have hu : u2.1 = u1.1 ∨ u2.1 = v1.1 := h12.imp (·.1) (·.1)
          rcases hu with h | h
          · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1 u1.1).mp u1.2
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2 u2.1).mp u2.2
            exact hne (h1.symm.trans ((congrArg H.connectedComponentMk h.symm).trans h2))
          · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1 v1.1).mp v1.2
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2 u2.1).mp u2.2
            exact hne (h1.symm.trans ((congrArg H.connectedComponentMk h.symm).trans h2))
    have hunion : H.edgeSet = ⋃ c : H.ConnectedComponent,
        (Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet := by
      ext x; induction x using Sym2.ind with
      | mk u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro huv
          let c := H.connectedComponentMk u
          have hu : u ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mpr rfl
          have hv : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr
            (SimpleGraph.ConnectedComponent.sound huv.symm.reachable)
          exact ⟨c, s(⟨u, hu⟩, ⟨v, hv⟩), huv, by simp⟩
        · rintro ⟨c, e, he, hex⟩
          induction e using Sym2.ind with
          | mk a b =>
            change s(a.1, b.1) = s(u, v) at hex
            rw [Sym2.eq_iff] at hex
            rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; exact he
            · rw [← h1, ← h2]; exact he.symm
    rw [hunion]
    have hfin : ∀ c : H.ConnectedComponent, ((Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet).Finite :=
      fun _ => Set.toFinite _
    have hset : (Finset.univ.biUnion fun c : H.ConnectedComponent =>
        ((Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet).toFinset : Set (Sym2 (Fin k)))
        = ⋃ c : H.ConnectedComponent, (Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet := by
      ext x; simp
    have hcard_eq : (⋃ c : H.ConnectedComponent, (Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet).ncard
        = (Finset.univ.biUnion fun c : H.ConnectedComponent =>
            ((Sym2.map Subtype.val) '' c.toSimpleGraph.edgeSet).toFinset).card := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hcard_eq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro c _
      rw [← Set.ncard_coe_finset, Set.coe_toFinset,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    · intro c1 _ c2 _ hne
      exact Finset.disjoint_iff_ne.mpr fun x hx1 y hx2 hxy => by
        subst hxy
        exact Set.disjoint_left.mp (hdisj c1 c2 hne) (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  have hcomp_bd : ∀ c : H.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard
        ≤ if Fintype.card c.supp = 4 then 4 else Fintype.card c.supp - 1 := fun c => by
    have h := card_edges_le_of_triangleFree_le_four c.toSimpleGraph (hc_le4 c)
      (fun a b d ⟨h1, h2, h3⟩ => hTF a.1 b.1 d.1 ⟨h1, h2, h3⟩)
    convert h using 2 <;> exact Fintype.card_congr (Equiv.refl _)
  by_cases hex4 : ∃ c0 : H.ConnectedComponent, Fintype.card c0.supp = 4
  · obtain ⟨c0, hc0⟩ := hex4
    have hother : ∀ c : H.ConnectedComponent, c ≠ c0 → Fintype.card c.supp - 1 = 0 := fun c hne => by
      have hpair : (Fintype.card c0.supp - 1) + (Fintype.card c.supp - 1) ≤ graphRank H := by
        rw [← hsum_comp]
        calc _ = ∑ x ∈ ({c0, c} : Finset H.ConnectedComponent), (Fintype.card x.supp - 1) := by
              rw [Finset.sum_pair hne.symm]
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hle4 : T.card ≤ 4 := by
      rw [hedge_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
      have h1 : c0.toSimpleGraph.edgeSet.ncard ≤ 4 := by
        simpa [hc0] using hcomp_bd c0
      have h2 : ∑ c ∈ Finset.univ.erase c0, c.toSimpleGraph.edgeSet.ncard = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
          have ho := hother c hne
          have hne4 : Fintype.card c.supp ≠ 4 := by omega
          have hcb := hcomp_bd c
          rw [if_neg hne4, ho] at hcb; omega
      omega
    omega
  · push Not at hex4
    have hle3 : T.card ≤ 3 := by
      rw [hedge_sum]
      calc _ ≤ ∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1) :=
            Finset.sum_le_sum fun c _ => by
              have hcb := hcomp_bd c; rw [if_neg (hex4 c)] at hcb; exact hcb
        _ = graphRank H := hsum_comp
        _ ≤ 3 := hrk3
    omega

/-- Any 4-cycle on 4 strictly ordered vertices `{i0 < i1 < i2 < i3}` is one of the 3 Hamiltonian 4-cycles. -/
private lemma four_cycle_hamiltonian_cases {α : Type*} [DecidableEq α]
    {T : Finset (Sym2 α)} {v0 v1 v2 v3 i0 i1 i2 i3 : α}
    (hT4 : T = {s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)})
    (hnd0 : [v0, v1, v2, v3].Nodup)
    (hset : ({v0, v1, v2, v3} : Finset α) = {i0, i1, i2, i3})
    (hnd_i : [i0, i1, i2, i3].Nodup) :
    T = {s(i0, i1), s(i1, i2), s(i2, i3), s(i0, i3)}
      ∨ T = {s(i0, i1), s(i1, i3), s(i2, i3), s(i0, i2)}
      ∨ T = {s(i0, i2), s(i1, i2), s(i1, i3), s(i0, i3)} := by
  have hrot : ∀ a b c d : α, T = {s(a, b), s(b, c), s(c, d), s(d, a)} →
      [a, b, c, d].Nodup → a = i0 → ({a, b, c, d} : Finset α) = {i0, i1, i2, i3} →
      T = {s(i0, i1), s(i1, i2), s(i2, i3), s(i0, i3)}
        ∨ T = {s(i0, i1), s(i1, i3), s(i2, i3), s(i0, i2)}
        ∨ T = {s(i0, i2), s(i1, i2), s(i1, i3), s(i0, i3)} := by
    intro a b c d hTeq hnd ha hseq
    subst ha
    have hnd' : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd
      exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2⟩
    have hi' : a ≠ i1 ∧ a ≠ i2 ∧ a ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd_i
      exact ⟨hnd_i.1.1, hnd_i.1.2.1, hnd_i.1.2.2, hnd_i.2.1.1, hnd_i.2.1.2, hnd_i.2.2⟩
    have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset α) → x = a ∨ x = i1 ∨ x = i2 ∨ x = i3 := by
      intro x hx; rw [hseq] at hx; simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    have h12 : ∀ (x y z : α),
        (x = i1 ∨ x = i2 ∨ x = i3) → (y = i1 ∨ y = i2 ∨ y = i3) → (z = i1 ∨ z = i2 ∨ z = i3) →
        x ≠ y → x ≠ z → y ≠ z →
        ({s(a, x), s(x, y), s(y, z), s(z, a)} : Finset (Sym2 α))
          = {s(a, i1), s(i1, i2), s(i2, i3), s(a, i3)}
        ∨ ({s(a, x), s(x, y), s(y, z), s(z, a)} : Finset (Sym2 α))
          = {s(a, i1), s(i1, i3), s(i2, i3), s(a, i2)}
        ∨ ({s(a, x), s(x, y), s(y, z), s(z, a)} : Finset (Sym2 α))
          = {s(a, i2), s(i1, i2), s(i1, i3), s(a, i3)} := by
      intro x y z hx hy hz hxy hxz hyz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      all_goals try exact absurd rfl hxz
      all_goals try exact absurd rfl hyz
      · left; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := z) (b := a)]
      · right; left; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := y) (b := z), Sym2.eq_swap (a := z) (b := a)]
      · right; right; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := z) (b := a)]
      · right; left; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := y) (b := z), Sym2.eq_swap (a := z) (b := a)]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
      · right; right; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := z) (b := a)]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
      · left; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := y) (b := z), Sym2.eq_swap (a := z) (b := a)]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
    have hb : b = i1 ∨ b = i2 ∨ b = i3 := (hmem b (by simp)).resolve_left hnd'.1.symm
    have hc : c = i1 ∨ c = i2 ∨ c = i3 := (hmem c (by simp)).resolve_left hnd'.2.1.symm
    have hd : d = i1 ∨ d = i2 ∨ d = i3 := (hmem d (by simp)).resolve_left hnd'.2.2.1.symm
    rw [hTeq]
    exact h12 b c d hb hc hd hnd'.2.2.2.1 hnd'.2.2.2.2.1 hnd'.2.2.2.2.2
  have hnd_decomp : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd0
    exact ⟨hnd0.1.1, hnd0.1.2.1, hnd0.1.2.2, hnd0.2.1.1, hnd0.2.1.2, hnd0.2.2⟩
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hnd_decomp
  have hi0 : i0 ∈ ({v0, v1, v2, v3} : Finset α) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
  rcases hi0 with h | h | h | h
  · exact hrot v0 v1 v2 v3 hT4 hnd0 h.symm hset
  · refine hrot v1 v2 v3 v0 (by rw [hT4]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]) ?_ h.symm
      (by rw [← hset]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨h12, h13, h01.symm⟩, ⟨h23, h02.symm⟩, h03.symm⟩
  · refine hrot v2 v3 v0 v1 (by rw [hT4]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]) ?_ h.symm
      (by rw [← hset]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨h23, h02.symm, h12.symm⟩, ⟨h03.symm, h13.symm⟩, h01⟩
  · refine hrot v3 v0 v1 v2 (by rw [hT4]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]) ?_ h.symm
      (by rw [← hset]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨h03.symm, h13.symm, h23.symm⟩, ⟨h01, h02⟩, h12⟩

/-- Sharp bound comparing `B_k(q)` and `G_k(q, 1)` for odd `q ≥ 2k + 3`:
`B_k(q) - G_k(q, 1) ≤ 3 * (k choose 4) * q⁻⁴ + 3 * k * 2^(k choose 2) * q⁻⁵`. -/
theorem Bk_sub_Gk_one_le_sharp {k q : ℕ} (hk : 4 ≤ k) (hodd : Odd q) (hq : 2 * k + 3 ≤ q) :
    Bk k q - Gk k q 1
      ≤ (3 * (Nat.choose k 4 : ℝ)) * ((q : ℝ)⁻¹) ^ 4
        + (3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)) * ((q : ℝ)⁻¹) ^ 5 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  have hq3 : 3 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  let w : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  let e : OddColor q ≃ Fin q := oddEquiv q hq3.le
  let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
  let P : Fin m → Equiv.Perm (Fin q) := fun s => p ^ s.val
  have hgood : GoodMatchingLaw p p⁻¹ := oddPerm_goodMatchingLaw hodd hq3.le
  have hchain : StandardTemplateChain p P :=
    ⟨fun s hs => by simp [P, hs],
     fun s t hst => Or.inl (by simp [P, ← hst, pow_succ'])⟩
  have hOcard : (standardOrdinary p).card = q - 3 := by
    have hEcard := standardExceptional_card hgood
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ (standardExceptional p))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp [standardOrdinary]; omega
  have hEcard : (standardExceptional p).card = 3 := standardExceptional_card hgood
  have hG1_eq : Gk (m + 1) q 1 = rowGaugeDensity P (constantRowLaw (m := m) w) :=
    Gk_one_eq_rowGaugeDensity hm hodd hq
  rw [show Bk (m + 1) q = bipPolynomial (m + 1) (q : ℝ)⁻¹ from bk_eq_bipPolynomial_of_pos hinv_pos]
  rw [hG1_eq, rowGaugeDensity_eq_ie_badProb hm P w]
  unfold bipPolynomial
  rw [← Finset.sum_sub_distrib]
  -- Helper: coordinate change for `rowGaugeBadProb` of any `H`.
  have hbad_cov : ∀ (H : SimpleGraph (Fin (m + 1))),
      rowGaugeBadProb P (constantRowLaw (m := m) w) H
        = ((Finset.univ : Finset (Fin (m + 1) → Fin q)).filter (fun y =>
            ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))).card
          * ((q : ℝ)⁻¹) ^ (m + 1) := by
    intro H
    rw [rowGaugeBadProb_constantRowLaw hm P w H]
    let cov : (Fin (m + 1) → Fin q) ≃ (Fin (m + 1) → Fin q) :=
      { toFun := fun a i => (p ^ i.val)⁻¹ (a i)
        invFun := fun y i => (p ^ i.val) (y i)
        left_inv := fun a => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    have hiff : ∀ y : Fin (m + 1) → Fin q,
        rowGaugeBadEvent P H (fun t _ => cov.symm y t)
          ↔ ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i) := by
      intro y; unfold rowGaugeBadEvent
      constructor
      · intro h i j hij hadj
        have heq := h i j hij hadj
        have h1 : (p ^ j.val) (y j) = (p ^ (j.val - 1)) (y i) := by
          change (p ^ j.val) (y j) = ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) ((p ^ i.val) (y i)) at heq
          have hcomm : p ^ (j.val - 1) * p ^ i.val = p ^ i.val * p ^ (j.val - 1) := by
            rw [← pow_add, ← pow_add, Nat.add_comm]
          have hrhs : ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) ((p ^ i.val) (y i)) = (p ^ (j.val - 1)) (y i) := by
            simp only [Equiv.Perm.mul_apply]
            have := congrArg (fun f : Equiv.Perm (Fin q) => f (y i)) hcomm
            simp only [Equiv.Perm.mul_apply] at this
            rw [this]; simp
          rwa [hrhs] at heq
        have h2 := congrArg (fun x => (p ^ j.val)⁻¹ x) h1
        rw [show (p ^ j.val)⁻¹ ((p ^ j.val) (y j)) = y j by simp] at h2
        rw [h2, show j.val = (j.val - 1) + 1 by omega, pow_succ]
        simp [Equiv.Perm.mul_apply, mul_inv_rev]
      · intro h i j hij hadj
        have hy := h i j hij hadj
        change (p ^ j.val) (y j) = ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) ((p ^ i.val) (y i))
        have hcomm : p ^ (j.val - 1) * p ^ i.val = p ^ i.val * p ^ (j.val - 1) := by
          rw [← pow_add, ← pow_add, Nat.add_comm]
        have hrhs : ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) ((p ^ i.val) (y i)) = (p ^ (j.val - 1)) (y i) := by
          simp only [Equiv.Perm.mul_apply]
          have := congrArg (fun f : Equiv.Perm (Fin q) => f (y i)) hcomm
          simp only [Equiv.Perm.mul_apply] at this
          rw [this]; simp
        rw [hrhs, hy, show j.val = (j.val - 1) + 1 by omega, pow_succ]
        simp [Equiv.Perm.mul_apply]
    rw [← Fintype.sum_equiv cov.symm _ _ fun _ => rfl]
    calc (∑ y : Fin (m + 1) → Fin q,
            if rowGaugeBadEvent P H (fun t _ => cov.symm y t) then ∏ j, w (cov.symm y j) else 0)
        = ∑ y : Fin (m + 1) → Fin q,
            if (∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))
            then ((q : ℝ)⁻¹) ^ (m + 1) else 0 := by
          apply Finset.sum_congr rfl; intro y _
          rw [hiff y]; simp [w, Finset.prod_const]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Helper: monotone 4-cycle edge set for a 4-subset `S`.
  let monoC4 : Finset (Fin (m + 1)) → Finset (Sym2 (Fin (m + 1))) := fun S =>
    if h : S.card = 4 then
      let eS := S.orderEmbOfFin h
      {s(eS 0, eS 1), s(eS 1, eS 2), s(eS 2, eS 3), s(eS 0, eS 3)}
    else ∅
  let monoC4s : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    ((Finset.univ : Finset (Fin (m + 1))).powersetCard 4).image monoC4
  let termDiff : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
      - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H
  -- Per-term bound: 0 unless `T ∈ monoC4s` (≤ 3 q⁻⁴) or `T.card ≥ 5` (≤ 3 k q⁻⁵).
  have hpt_bd : ∀ T ∈ (allEdges (m + 1)).powerset,
      termDiff T ≤ (if T ∈ monoC4s then 3 * ((q : ℝ)⁻¹) ^ 4 else 0)
        + (if 5 ≤ T.card then 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 else 0) := by
    intro T hT
    have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp hT
    let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    have hEdgeSet : H.edgeSet = (T : Set (Sym2 (Fin (m + 1)))) := by
      ext x; simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Set.mem_setOf_eq,
        and_iff_left_iff_imp]
      intro hx; exact mem_allEdges.mp (hTsub hx)
    have hnn4 : 0 ≤ (if T ∈ monoC4s then 3 * ((q : ℝ)⁻¹) ^ 4 else 0) := by
      split_ifs <;> positivity
    have hnn5 : 0 ≤ (if 5 ≤ T.card then 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 else 0) := by
      split_ifs <;> positivity
    -- Case 1: `H` is acyclic → exact cancellation.
    by_cases hA : H.IsAcyclic
    · have hbip : H.IsBipartite := isBipartite_of_isAcyclic' hA
      have hG_eq : rowGaugeBadProb P (constantRowLaw (m := m) w) H = ((q : ℝ)⁻¹) ^ graphRank H := by
        rw [rowGaugeBadProb_constantRowLaw_eq_prod_components hm P w H]
        letI : Fintype H.ConnectedComponent := SetLike.instFintype
        letI : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
        have hcomp : ∀ c : H.ConnectedComponent,
            componentBadProb P w H c = ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) := fun c => by
          obtain ⟨r⟩ := c.connected_toSimpleGraph.nonempty
          rw [componentBadProb_eq_rootSum P w hA c r]
          simp only [w, Finset.prod_const, Finset.card_univ, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_fin]
          have hcpos : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
          rw [show Fintype.card c.supp = (Fintype.card c.supp - 1) + 1 by omega, pow_succ']
          field_simp [hqpos.ne']
          simp
        calc ∏ c : H.ConnectedComponent, componentBadProb P w H c
            = ∏ c : H.ConnectedComponent, ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 1) :=
              Finset.prod_congr rfl fun c _ => hcomp c
          _ = ((q : ℝ)⁻¹) ^ (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1)) :=
              Finset.prod_pow_eq_pow_sum _ _ _
          _ = ((q : ℝ)⁻¹) ^ graphRank H := by
              congr 1
              have hsum := sum_component_card_supp_eq (m := m) (H := H)
              have hpos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card c.supp := fun c =>
                Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
              have htot : (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1))
                  + Fintype.card H.ConnectedComponent
                  = ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
                calc _ = ∑ c : H.ConnectedComponent, ((Fintype.card c.supp - 1) + 1) := by
                      rw [Finset.sum_add_distrib]; simp
                  _ = _ := Finset.sum_congr rfl fun c _ => by have := hpos c; omega
              unfold graphRank
              have hc_eq : Nat.card H.ConnectedComponent = Fintype.card H.ConnectedComponent :=
                Nat.card_eq_fintype_card
              have hv_eq : Nat.card (Fin (m + 1)) = m + 1 := by
                rw [Nat.card_eq_fintype_card, Fintype.card_fin]
              rw [hc_eq, hv_eq]
              omega
      have hdiff0 : termDiff T = 0 := by dsimp [termDiff]; rw [if_pos hbip, hG_eq]; ring
      rw [hdiff0]; linarith
    -- Case 2: `H` contains a triangle → both terms vanish.
    by_cases hTri : ∃ a b c : Fin (m + 1), H.Adj a b ∧ H.Adj b c ∧ H.Adj a c
    · obtain ⟨a, b, c, hab, hbc, hac⟩ := hTri
      have hnotBip : ¬ H.IsBipartite := fun ⟨col⟩ => by
        have h1 : (col a).val ≠ (col b).val := fun h => col.valid hab (Fin.ext h)
        have h2 : (col b).val ≠ (col c).val := fun h => col.valid hbc (Fin.ext h)
        have h3 : (col a).val ≠ (col c).val := fun h => col.valid hac (Fin.ext h)
        have := (col a).isLt; have := (col b).isLt; have := (col c).isLt; omega
      have hG0 : rowGaugeBadProb P (constantRowLaw (m := m) w) H = 0 := by
        rw [hbad_cov H]
        apply mul_eq_zero_of_left
        norm_cast
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
        have hy' : ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i) :=
          (Finset.mem_filter.mp hy).2
        have hbad_pair : ∀ x y' z : Fin (m + 1), x.val < y'.val → y'.val < z.val →
            H.Adj x y' → H.Adj y' z → H.Adj x z → False := fun x y' z hxy hyz h1 h2 h3 => by
          have e1 := hy' x y' hxy h1
          have e2 := hy' y' z hyz h2
          have e3 := hy' x z (lt_trans hxy hyz) h3
          have hzy : y z = y y' := e3.trans e1.symm
          rw [e2] at hzy
          exact goodMatchingLaw_pinv_ne_self hgood (y y') hzy
        have hne_ab : a ≠ b := H.ne_of_adj hab
        have hne_bc : b ≠ c := H.ne_of_adj hbc
        have hne_ac : a ≠ c := H.ne_of_adj hac
        rcases lt_or_gt_of_ne hne_ab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hne_bc with h2 | h2 <;>
        rcases lt_or_gt_of_ne hne_ac with h3 | h3
        · exact hbad_pair a b c h1 h2 hab hbc hac
        · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
        · exact hbad_pair a c b h3 h2 hac hbc.symm hab
        · exact hbad_pair c a b h3 h1 hac.symm hab hbc.symm
        · exact hbad_pair b a c h1 h3 hab.symm hac hbc
        · exact hbad_pair b c a h2 h3 hbc hac.symm hab.symm
        · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
        · exact hbad_pair c b a h2 h1 hbc.symm hab.symm hac.symm
      have hdiff0 : termDiff T = 0 := by
        change (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
            - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H = 0
        rw [if_neg hnotBip, hG0]; ring
      rw [hdiff0]; linarith
    -- Now `H` is cyclic and triangle-free, so `4 ≤ T.card`!
    push Not at hTri
    have hcard_ge4 : 4 ≤ T.card := by
      obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
      have hsub : c.edges.toFinset ⊆ T := fun x hx => by
        have := c.edges_subset_edgeSet (List.mem_toFinset.mp hx)
        rwa [hEdgeSet] at this
      have hlen_le : c.edges.length ≤ T.card := by
        have := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hc.edges_nodup] at this
      have hlen3 : 3 ≤ c.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hc.three_le_length
      by_contra hlt4
      have hlen_eq3 : c.length = 3 := by
        have hc3 : 3 ≤ c.length := hc.three_le_length
        rw [SimpleGraph.Walk.length_edges] at hlen_le; omega
      let a := c.getVert 0; let b := c.getVert 1; let d := c.getVert 2
      have h1 : H.Adj a b := c.adj_getVert_succ (by omega)
      have h2 : H.Adj b d := c.adj_getVert_succ (by omega)
      have h3 : H.Adj d a := by
        have h := c.adj_getVert_succ (i := 2) (by omega)
        have h3v : c.getVert (2 + 1) = c.getVert 0 := by
          rw [show 2 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
        rwa [h3v] at h
      exact absurd h3.symm (hTri a b d h1 h2)
    -- Case 3: `T.card = 4` (a 4-cycle on 4 vertices).
    by_cases hcard4 : T.card = 4
    · obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
      have hsub : c.edges.toFinset ⊆ T := fun x hx => by
        have := c.edges_subset_edgeSet (List.mem_toFinset.mp hx)
        rwa [hEdgeSet] at this
      have hlen_le : c.edges.length ≤ T.card := by
        have := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hc.edges_nodup] at this
      have hlen_ne3 : c.length ≠ 3 := fun h3 => by
        have h1 : H.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
        have h2 : H.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
        have h3' : H.Adj (c.getVert 2) (c.getVert 0) := by
          have h := c.adj_getVert_succ (i := 2) (by omega)
          have h3v : c.getVert (2 + 1) = c.getVert 0 := by
            rw [show 2 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
          rwa [h3v] at h
        exact absurd h3'.symm (hTri _ _ _ h1 h2)
      have hlen3 : 3 ≤ c.length := hc.three_le_length
      have hlen4 : c.length = 4 := by rw [SimpleGraph.Walk.length_edges] at hlen_le; omega
      have hT_eq_c : T = c.edges.toFinset :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges, hlen4, hcard4])).symm
      have h4vert : ∃ v0 v1 v2 v3 : Fin (m + 1),
          T = {s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)} ∧ [v0, v1, v2, v3].Nodup := by
        cases c with
        | nil => simp at hlen4
        | cons ha1 c1 =>
          cases c1 with
          | nil => simp at hlen4
          | cons ha2 c2 =>
            cases c2 with
            | nil => simp at hlen4
            | cons ha3 c3 =>
              cases c3 with
              | nil => simp at hlen4
              | cons ha4 c4 =>
                cases c4 with
                | nil =>
                  rename_i v1 v2 v3
                  have hT4' : T = {s(v, v1), s(v1, v2), s(v2, v3), s(v3, v)} := by
                    rw [hT_eq_c]; ext x; simp [SimpleGraph.Walk.edges]
                  have hnd_tail : [v1, v2, v3, v].Nodup := by
                    have := hc.support_nodup; simpa [SimpleGraph.Walk.support] using this
                  have hnd0 : [v, v1, v2, v3].Nodup := by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                      List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd_tail ⊢
                    rcases hnd_tail with ⟨⟨h12, h13, h10⟩, ⟨h23, h20⟩, h30⟩
                    exact ⟨⟨Ne.symm h10, Ne.symm h20, Ne.symm h30⟩, ⟨h12, h13⟩, h23⟩
                  exact ⟨v, v1, v2, v3, hT4', hnd0⟩
                | cons _ _ => simp at hlen4
      obtain ⟨v0, v1, v2, v3, hT4, hnd0⟩ := h4vert
      have hnd : [v1, v2, v3, v0].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd0 ⊢
        rcases hnd0 with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
        exact ⟨⟨h12, h13, Ne.symm h01⟩, ⟨h23, Ne.symm h02⟩, Ne.symm h03⟩
      let S4 : Finset (Fin (m + 1)) := {v0, v1, v2, v3}
      have hS4_card : S4.card = 4 := by
        have hlen := List.toFinset_card_of_nodup hnd0
        simpa [S4] using hlen
      have hbip4 : H.IsBipartite := by
        refine ⟨SimpleGraph.Coloring.mk (fun x => if x = v0 ∨ x = v2 then 0 else 1) ?_⟩
        intro a b hab
        have hmem : s(a, b) ∈ T := by
          have := (SimpleGraph.mem_edgeSet H).mpr hab
          rwa [hEdgeSet, Finset.mem_coe] at this
        rw [hT4] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd0
        rcases hnd0 with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
        rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
            Ne.symm h12, Ne.symm h13, Ne.symm h23]
      have hrank4 : graphRank H = 3 := by
        letI : Fintype H.ConnectedComponent := SetLike.instFintype
        letI : ∀ cc : H.ConnectedComponent, Fintype cc.supp := fun _ => Fintype.ofFinite _
        let c0 := H.connectedComponentMk v0
        have hc0_eq : c0.supp = (S4 : Set (Fin (m + 1))) := by
          ext x; rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          constructor
          · intro hx
            obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hx
            cases walk with
            | nil => simp [S4]
            | @cons _ w _ hadj _ =>
              have hmem : s(x, w) ∈ T := by
                have := (SimpleGraph.mem_edgeSet H).mpr hadj
                rwa [hEdgeSet, Finset.mem_coe] at this
              rw [hT4] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
              rcases hmem with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
                (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp [S4]
          · intro hx
            have ha1 : H.Adj v0 v1 := by rw [← SimpleGraph.mem_edgeSet, hEdgeSet, hT4]; simp
            have ha2 : H.Adj v1 v2 := by rw [← SimpleGraph.mem_edgeSet, hEdgeSet, hT4]; simp
            have ha3 : H.Adj v2 v3 := by rw [← SimpleGraph.mem_edgeSet, hEdgeSet, hT4]; simp
            simp only [Finset.mem_coe, S4, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · rfl
            · exact (SimpleGraph.ConnectedComponent.sound ha1.reachable).symm
            · exact (SimpleGraph.ConnectedComponent.sound (ha1.reachable.trans ha2.reachable)).symm
            · exact (SimpleGraph.ConnectedComponent.sound
                ((ha1.reachable.trans ha2.reachable).trans ha3.reachable)).symm
        have hsing : ∀ cc : H.ConnectedComponent, cc ≠ c0 → Fintype.card cc.supp = 1 := by
          intro cc hne
          obtain ⟨x, hx⟩ := cc.connected_toSimpleGraph.nonempty
          refine Fintype.card_eq_one_iff.mpr ⟨⟨x, hx⟩, fun ⟨y, hy⟩ => Subtype.ext ?_⟩
          have hxS : x ∉ S4 := fun h => hne ((SimpleGraph.ConnectedComponent.mem_supp_iff cc x).mp hx |>.symm.trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c0 x).mp (by rwa [hc0_eq])))
          obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact
            (((SimpleGraph.ConnectedComponent.mem_supp_iff cc y).mp hy).trans
             ((SimpleGraph.ConnectedComponent.mem_supp_iff cc x).mp hx).symm)
          cases walk with
          | nil => rfl
          | @cons _ w _ hadj _ =>
            exfalso
            have hmem : s(y, w) ∈ T := by
              have := (SimpleGraph.mem_edgeSet H).mpr hadj
              rwa [hEdgeSet, Finset.mem_coe] at this
            rw [hT4] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
            have hyS : y ∈ S4 := by
              rcases hmem with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
                (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp [S4]
            have hcy : H.connectedComponentMk y = c0 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c0 y).mp (by rw [hc0_eq]; exact hyS)
            have hcc : cc = c0 := ((SimpleGraph.ConnectedComponent.mem_supp_iff cc y).mp hy).symm.trans hcy
            have hx_c0 : x ∈ c0.supp := by rwa [← hcc]
            rw [hc0_eq] at hx_c0
            exact hxS hx_c0
        have hsum := sum_component_card_supp_eq (m := m) (H := H)
        have h1 : (∑ cc : H.ConnectedComponent, (Fintype.card cc.supp - 1)) = 3 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
          have hc0_card : Fintype.card c0.supp = 4 := by
            have h1 := Set.ncard_coe_finset S4
            rw [← hc0_eq, Set.ncard_eq_toFinset_card'] at h1
            have h2 : c0.supp.toFinset.card = Fintype.card c0.supp := Set.toFinset_card c0.supp
            omega
          have h0 : ∑ cc ∈ Finset.univ.erase c0, (Fintype.card cc.supp - 1) = 0 :=
            Finset.sum_eq_zero fun cc hcc => by rw [hsing cc (Finset.mem_erase.mp hcc).1]; rfl
          omega
        have hpos : ∀ cc : H.ConnectedComponent, 1 ≤ Fintype.card cc.supp := fun cc =>
          Fintype.card_pos_iff.mpr cc.connected_toSimpleGraph.nonempty
        have : (∑ cc : H.ConnectedComponent, (Fintype.card cc.supp - 1))
            + Fintype.card H.ConnectedComponent
            = ∑ cc : H.ConnectedComponent, Fintype.card cc.supp := by
          calc _ = ∑ cc : H.ConnectedComponent, ((Fintype.card cc.supp - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
            _ = _ := Finset.sum_congr rfl fun cc _ => by have := hpos cc; omega
        unfold graphRank
        rw [Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
          Nat.card_eq_fintype_card (α := H.ConnectedComponent)]
        omega
      -- Count valid `y` assignments: outside `S4` arbitrary (`q^(m-3)`), on `S4` determined by `y(eS 0)`!
      let eS := S4.orderEmbOfFin hS4_card
      let i0 := eS 0; let i1 := eS 1; let i2 := eS 2; let i3 := eS 3
      have h01 : i0.val < i1.val := eS.strictMono (by decide)
      have h12 : i1.val < i2.val := eS.strictMono (by decide)
      have h23 : i2.val < i3.val := eS.strictMono (by decide)
      have hS4_eq : S4 = {i0, i1, i2, i3} := by
        ext x; constructor
        · intro hx
          set t : Fin 4 := (S4.orderIsoOfFin hS4_card).symm ⟨x, hx⟩
          have htx : eS t = x := congrArg Subtype.val ((S4.orderIsoOfFin hS4_card).apply_symm_apply ⟨x, hx⟩)
          have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
            have := t.isLt
            by_cases h0 : t.val = 0
            · left; exact Fin.ext h0
            · by_cases h1 : t.val = 1
              · right; left; exact Fin.ext h1
              · by_cases h2 : t.val = 2
                · right; right; left; exact Fin.ext h2
                · right; right; right; exact Fin.ext (by omega)
          rcases ht with h | h | h | h <;> rw [h] at htx <;> simp [i0, i1, i2, i3, ← htx]
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S4 hS4_card _
      have hcyc_cases :
          T = {s(i0, i1), s(i1, i2), s(i2, i3), s(i0, i3)}
          ∨ T = {s(i0, i1), s(i1, i3), s(i2, i3), s(i0, i2)}
          ∨ T = {s(i0, i2), s(i1, i2), s(i1, i3), s(i0, i3)} := by
        have hnd_i : [i0, i1, i2, i3].Nodup := by
          have hne01 : i0 ≠ i1 := Fin.ne_of_lt h01
          have hne02 : i0 ≠ i2 := Fin.ne_of_lt (lt_trans h01 h12)
          have hne03 : i0 ≠ i3 := Fin.ne_of_lt (lt_trans h01 (lt_trans h12 h23))
          have hne12 : i1 ≠ i2 := Fin.ne_of_lt h12
          have hne13 : i1 ≠ i3 := Fin.ne_of_lt (lt_trans h12 h23)
          have hne23 : i2 ≠ i3 := Fin.ne_of_lt h23
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or]
          exact ⟨⟨hne01, hne02, hne03⟩, ⟨hne12, hne13⟩, hne23⟩
        exact four_cycle_hamiltonian_cases hT4 hnd0 hS4_eq hnd_i
      -- Helper to count valid assignments `y` for a 4-cycle on `{i0, i1, i2, i3}`!
      have hcard_with_cond : ∀ (f1 f2 f3 : Equiv.Perm (Fin q)) (P0 : Fin q → Prop) [DecidablePred P0],
          (∀ y : Fin (m + 1) → Fin q,
            (∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))
              ↔ P0 (y i0) ∧ y i1 = f1 (y i0) ∧ y i2 = f2 (y i0) ∧ y i3 = f3 (y i0)) →
          rowGaugeBadProb P (constantRowLaw (m := m) w) H
            = ((Finset.univ.filter P0).card : ℝ) * ((q : ℝ)⁻¹) ^ 4 := by
        intro f1 f2 f3 P0 _ hiff
        rw [hbad_cov H]
        have hS4_card_eq : (S4ᶜ : Finset (Fin (m + 1))).card = m + 1 - 4 := by
          have := Finset.card_compl S4; simp [hS4_card] at this; exact this
        let mkY : Fin q × (↥(S4ᶜ : Finset (Fin (m + 1))) → Fin q) → (Fin (m + 1) → Fin q) :=
          fun ⟨z, r⟩ t =>
            if ht : t = i0 then z
            else if h1 : t = i1 then f1 z
            else if h2 : t = i2 then f2 z
            else if h3 : t = i3 then f3 z
            else r ⟨t, by
              rw [Finset.mem_compl, hS4_eq]; simp [ht, h1, h2, h3]⟩
        have hbij : ((Finset.univ : Finset (Fin (m + 1) → Fin q)).filter (fun y =>
            ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))).card
            = (Finset.univ.filter P0).card * q ^ (m + 1 - 4) := by
          have h1 : (Finset.univ.filter P0).card * q ^ (m + 1 - 4)
              = ((Finset.univ.filter P0) ×ˢ (Finset.univ : Finset (↥(S4ᶜ : Finset (Fin (m + 1))) → Fin q))).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS4_card_eq]
          rw [h1]; symm
          refine Finset.card_bij (fun ⟨z, r⟩ _ => mkY (z, r)) ?_ ?_ ?_
          · intro ⟨z, r⟩ hzr
            have hz : P0 z := (Finset.mem_filter.mp (Finset.mem_product.mp hzr).1).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩
            have hne01 : i0 ≠ i1 := Fin.ne_of_lt h01
            have hne02 : i0 ≠ i2 := Fin.ne_of_lt (lt_trans h01 h12)
            have hne03 : i0 ≠ i3 := Fin.ne_of_lt (lt_trans h01 (lt_trans h12 h23))
            have hne12 : i1 ≠ i2 := Fin.ne_of_lt h12
            have hne13 : i1 ≠ i3 := Fin.ne_of_lt (lt_trans h12 h23)
            have hne23 : i2 ≠ i3 := Fin.ne_of_lt h23
            simp [mkY, hz, hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm]
          · intro ⟨z1, r1⟩ _ ⟨z2, r2⟩ _ heq
            have hz : z1 = z2 := by simpa [mkY] using congrFun heq i0
            subst hz; congr 1; funext ⟨t, ht⟩
            have : t ∉ ({i0, i1, i2, i3} : Finset _) := by rw [← hS4_eq]; exact Finset.mem_compl.mp ht
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
            simpa [mkY, this.1, this.2.1, this.2.2.1, this.2.2.2] using congrFun heq t
          · intro y hy
            obtain ⟨hz, h1, h2, h3⟩ := (hiff y).mp (Finset.mem_filter.mp hy).2
            refine ⟨(y i0, fun t => y t.1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, Finset.mem_univ _⟩, funext fun t => ?_⟩
            by_cases t0 : t = i0
            · subst t0; simp [mkY]
            · by_cases t1 : t = i1
              · subst t1; simp [mkY, t0, h1]
              · by_cases t2 : t = i2
                · subst t2; simp [mkY, t0, t1, h2]
                · by_cases t3 : t = i3
                  · subst t3; simp [mkY, t0, t1, t2, h3]
                  · simp [mkY, t0, t1, t2, t3]
        have hpow : (q : ℝ) ^ (m + 1 - 4) * ((q : ℝ)⁻¹) ^ (m + 1) = ((q : ℝ)⁻¹) ^ 4 := by
          have hm4 : 4 ≤ m + 1 := hk
          conv_lhs => arg 2; rw [show m + 1 = (m + 1 - 4) + 4 by omega]
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqpos.ne', one_pow, one_mul]
        rw [← hpow, ← mul_assoc]
        congr 1
        have hcard_eq : ∀ s : Finset (Fin (m + 1) → Fin q),
            (∀ y, y ∈ s ↔ ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i)) →
            s.card = (Finset.univ.filter P0).card * q ^ (m + 1 - 4) := fun s hs => by
          rw [show s = Finset.univ.filter (fun y : Fin (m + 1) → Fin q =>
              ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i)) from
            Finset.ext fun y => by rw [hs y]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
          exact hbij
        exact_mod_cast hcard_eq _ fun y => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩
      rcases hcyc_cases with hC1 | hC2 | hC3
      · have hmem_mono : T ∈ monoC4s := by
          refine Finset.mem_image.mpr ⟨S4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS4_card⟩, ?_⟩
          simp only [monoC4, dif_pos hS4_card]
          convert hC1.symm using 2
        have hG4 := hcard_with_cond p⁻¹ (p⁻¹ ^ 2) (p⁻¹ ^ 3) (fun z => z ∈ standardOrdinary p) fun y => by
          have hadj_iff : ∀ a b : Fin (m + 1), a.val < b.val →
              (H.Adj a b ↔ (a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i2) ∨ (a = i2 ∧ b = i3) ∨ (a = i0 ∧ b = i3)) := by
            intro a b hab; rw [← SimpleGraph.mem_edgeSet, hEdgeSet, Finset.mem_coe, hC1]
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            have h02 : i0.val < i2.val := lt_trans h01 h12
            have h03 : i0.val < i3.val := lt_trans h02 h23
            have h13 : i1.val < i3.val := lt_trans h12 h23
            constructor
            · rintro ((h | h) | (h | h) | (h | h) | (h | h))
              · exact Or.inl h
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inl h)
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inl h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inr h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · left; left; exact ⟨rfl, rfl⟩
              · right; left; left; exact ⟨rfl, rfl⟩
              · right; right; left; left; exact ⟨rfl, rfl⟩
              · right; right; right; left; exact ⟨rfl, rfl⟩
          constructor
          · intro hy
            have e1 := hy i0 i1 h01 ((hadj_iff _ _ h01).mpr (Or.inl ⟨rfl, rfl⟩))
            have e2 := hy i1 i2 h12 ((hadj_iff _ _ h12).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have e3 := hy i2 i3 h23 ((hadj_iff _ _ h23).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            have h03 : i0.val < i3.val := lt_trans h01 (lt_trans h12 h23)
            have e4 := hy i0 i3 h03 ((hadj_iff _ _ h03).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            have h2eq : y i2 = (p⁻¹ ^ 2) (y i0) := by rw [e2, e1]; simp [pow_two, Equiv.Perm.mul_apply]
            have h3eq : y i3 = (p⁻¹ ^ 3) (y i0) := by rw [e3, h2eq]; simp [pow_succ', Equiv.Perm.mul_apply]
            have hO : y i0 ∈ standardOrdinary p := by
              rw [mem_standardOrdinary_iff]
              have hc : (p⁻¹ ^ 3) (y i0) = p⁻¹ (y i0) := h3eq.symm.trans e4
              have hc' := congrArg (fun x => (p ^ 3 : Equiv.Perm (Fin q)) x) hc
              simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using hc'.symm
            exact ⟨hO, e1, h2eq, h3eq⟩
          · rintro ⟨hO, e1, e2, e3⟩ a b hab hadj
            have hcases := (hadj_iff a b hab).mp hadj
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact e1
            · rw [e2, e1]; simp [pow_two, Equiv.Perm.mul_apply]
            · rw [e3, e2]; simp [pow_succ', Equiv.Perm.mul_apply]
            · rw [e3]
              have h2 : (p ^ 2) (y i0) = y i0 := (mem_standardOrdinary_iff p (y i0)).mp hO
              have h2' := congrArg (fun x => (p⁻¹ ^ 3 : Equiv.Perm (Fin q)) x) h2
              simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using h2'.symm
        have hdiff_eq : termDiff T = 3 * ((q : ℝ)⁻¹) ^ 4 := by
          change (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
              - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H
              = 3 * ((q : ℝ)⁻¹) ^ 4
          rw [if_pos hbip4, hcard4, hrank4, hG4]
          rw [show Finset.univ.filter (fun z => z ∈ standardOrdinary p) = standardOrdinary p by ext z; simp, hOcard]
          have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := Nat.cast_sub hq3.le
          rw [hcast]; norm_num; field_simp [hqpos.ne']; ring
        rw [hdiff_eq, if_pos hmem_mono]; linarith
      · have hG4 := hcard_with_cond p⁻¹ (p⁻¹) (p⁻¹ ^ 2) (fun _ => True) fun y => by
          have hadj_iff : ∀ a b : Fin (m + 1), a.val < b.val →
              (H.Adj a b ↔ (a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i3) ∨ (a = i2 ∧ b = i3) ∨ (a = i0 ∧ b = i2)) := by
            intro a b hab; rw [← SimpleGraph.mem_edgeSet, hEdgeSet, Finset.mem_coe, hC2]
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            have h02 : i0.val < i2.val := lt_trans h01 h12
            have h13 : i1.val < i3.val := lt_trans h12 h23
            constructor
            · rintro ((h | h) | (h | h) | (h | h) | (h | h))
              · exact Or.inl h
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inl h)
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inl h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inr h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · left; left; exact ⟨rfl, rfl⟩
              · right; left; left; exact ⟨rfl, rfl⟩
              · right; right; left; left; exact ⟨rfl, rfl⟩
              · right; right; right; left; exact ⟨rfl, rfl⟩
          constructor
          · intro hy
            have h02 : i0.val < i2.val := lt_trans h01 h12
            have h13 : i1.val < i3.val := lt_trans h12 h23
            have e1 := hy i0 i1 h01 ((hadj_iff _ _ h01).mpr (Or.inl ⟨rfl, rfl⟩))
            have e2 := hy i1 i3 h13 ((hadj_iff _ _ h13).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have e4 := hy i0 i2 h02 ((hadj_iff _ _ h02).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            exact ⟨trivial, e1, e4, by rw [e2, e1]; simp [pow_two, Equiv.Perm.mul_apply]⟩
          · rintro ⟨_, e1, e2, e3⟩ a b hab hadj
            rcases (hadj_iff a b hab).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact e1
            · rw [e3, e1]; simp [pow_two, Equiv.Perm.mul_apply]
            · rw [e3, e2]; simp [pow_two, Equiv.Perm.mul_apply]
            · exact e2
        have hdiff0 : termDiff T = 0 := by
          change (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
              - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H = 0
          rw [if_pos hbip4, hcard4, hrank4, hG4]
          rw [show Finset.univ.filter (fun _ : Fin q => True) = Finset.univ by ext z; simp]
          simp [Finset.card_univ, Fintype.card_fin]; field_simp [hqpos.ne']; ring
        rw [hdiff0]; linarith
      · have hG4 := hcard_with_cond 1 p⁻¹ p⁻¹ (fun _ => True) fun y => by
          have hadj_iff : ∀ a b : Fin (m + 1), a.val < b.val →
              (H.Adj a b ↔ (a = i0 ∧ b = i2) ∨ (a = i1 ∧ b = i2) ∨ (a = i1 ∧ b = i3) ∨ (a = i0 ∧ b = i3)) := by
            intro a b hab; rw [← SimpleGraph.mem_edgeSet, hEdgeSet, Finset.mem_coe, hC3]
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            have h02 : i0.val < i2.val := lt_trans h01 h12
            have h03 : i0.val < i3.val := lt_trans h02 h23
            have h13 : i1.val < i3.val := lt_trans h12 h23
            constructor
            · rintro ((h | h) | (h | h) | (h | h) | (h | h))
              · exact Or.inl h
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inl h)
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inl h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
              · exact Or.inr (Or.inr (Or.inr h))
              · exfalso; rcases h with ⟨rfl, rfl⟩; omega
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · left; left; exact ⟨rfl, rfl⟩
              · right; left; left; exact ⟨rfl, rfl⟩
              · right; right; left; left; exact ⟨rfl, rfl⟩
              · right; right; right; left; exact ⟨rfl, rfl⟩
          constructor
          · intro hy
            have h02 : i0.val < i2.val := lt_trans h01 h12
            have e1 := hy i0 i2 h02 ((hadj_iff _ _ h02).mpr (Or.inl ⟨rfl, rfl⟩))
            have e2 := hy i1 i2 h12 ((hadj_iff _ _ h12).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have h03 : i0.val < i3.val := lt_trans h02 h23
            have e4 := hy i0 i3 h03 ((hadj_iff _ _ h03).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            have hy1 : y i1 = y i0 := p⁻¹.injective (e2.symm.trans e1)
            exact ⟨trivial, hy1, e1, e4⟩
          · rintro ⟨_, e1, e2, e3⟩ a b hab hadj
            rcases (hadj_iff a b hab).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact e2
            · simp [e1, e2]
            · simp [e1, e3]
            · exact e3
        have hdiff0 : termDiff T = 0 := by
          change (if H.IsBipartite then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank H else 0)
              - (-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H = 0
          rw [if_pos hbip4, hcard4, hrank4, hG4]
          rw [show Finset.univ.filter (fun _ : Fin q => True) = Finset.univ by ext z; simp]
          simp [Finset.card_univ, Fintype.card_fin]; field_simp [hqpos.ne']; ring
        rw [hdiff0]; linarith
    -- Case 4: `T.card ≥ 5` (cyclic and triangle-free, so `4 ≤ graphRank H`).
    have hcard5 : 5 ≤ T.card := by omega
    have hrank4 : 4 ≤ graphRank H :=
      four_le_graphRank_of_triangleFree_card_ge_five hTsub hcard5
        (fun a b c ⟨h1, h2, h3⟩ => hTri a b c h1 h2 h3)
    have hG_bound : termDiff T ≤ 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 := by
      letI : Fintype H.ConnectedComponent := SetLike.instFintype
      letI : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
      have hrank_sum : ∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1) = graphRank H := by
        have hsum := sum_component_card_supp_eq (m := m) (H := H)
        have hpos : ∀ c : H.ConnectedComponent, 1 ≤ Fintype.card c.supp := fun c =>
          Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
        have : (∑ c : H.ConnectedComponent, (Fintype.card c.supp - 1))
            + Fintype.card H.ConnectedComponent
            = ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
          calc _ = ∑ c : H.ConnectedComponent, ((Fintype.card c.supp - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
            _ = _ := Finset.sum_congr rfl fun c _ => by have := hpos c; omega
        unfold graphRank
        rw [Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
          Nat.card_eq_fintype_card (α := H.ConnectedComponent)]
        omega
      by_cases hbip : H.IsBipartite
      · -- Bipartite case: use `hbad_cov` directly; every choice of roots in `O` extends via the 2-coloring.
        have hbip_keep : H.IsBipartite := hbip
        obtain ⟨col⟩ := hbip
        have hex_r : ∀ c : H.ConnectedComponent, ∃ v : Fin (m + 1), v ∈ c.supp := fun c =>
          let x := Classical.choice c.connected_toSimpleGraph.nonempty; ⟨x.1, x.2⟩
        choose root hroot using hex_r
        have hG_ge : (1 - 3 * (q : ℝ)⁻¹) ^ (m + 1) * ((q : ℝ)⁻¹) ^ graphRank H
            ≤ rowGaugeBadProb P (constantRowLaw (m := m) w) H := by
          rw [hbad_cov H]
          let goodY : Finset (Fin (m + 1) → Fin q) :=
            Finset.univ.filter (fun y => ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))
          let rootsO : Finset (H.ConnectedComponent → Fin q) :=
            Finset.univ.filter (fun z => ∀ c, z c ∈ standardOrdinary p)
          let mkBip : (H.ConnectedComponent → Fin q) → (Fin (m + 1) → Fin q) := fun z v =>
            let c := H.connectedComponentMk v
            if col v = col (root c) then z c else p (z c)
          have hcard_ge : (q - 3) ^ Fintype.card H.ConnectedComponent ≤ goodY.card := by
            have hroots_card : rootsO.card = (q - 3) ^ Fintype.card H.ConnectedComponent := by
              have : rootsO = Fintype.piFinset (fun _ : H.ConnectedComponent => standardOrdinary p) := by
                ext z; simp [rootsO, Fintype.mem_piFinset]
              rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hOcard]
            rw [← hroots_card]
            refine Finset.card_le_card_of_injOn mkBip ?_ ?_
            · intro z hz
              have hzO : ∀ c, z c ∈ standardOrdinary p := (Finset.mem_filter.mp hz).2
              rw [Finset.mem_coe]
              simp only [goodY, Finset.mem_filter, Finset.mem_univ, true_and]
              intro i j _ hadj
              have hsame : H.connectedComponentMk i = H.connectedComponentMk j :=
                SimpleGraph.ConnectedComponent.sound hadj.reachable
              set c := H.connectedComponentMk i
              have hne_c : col i ≠ col j := col.valid hadj
              have hfin_ne : ∀ a b r : Fin 2, a ≠ b → (a = r ↔ b ≠ r) := by
                intro a b r hab; fin_cases a <;> fin_cases b <;> fin_cases r <;> simp_all
              have hiff := hfin_ne (col i) (col j) (col (root c)) hne_c
              have hpinv := goodMatchingLaw_pinv_eq_p_on_O (hzO c)
              have h2 : p (p (z c)) = z c := by
                have := goodMatchingLaw_pow_two_on_O (z c) (hzO c)
                simpa [pow_two, Equiv.Perm.mul_apply] using this
              dsimp only [mkBip]
              have hci : H.connectedComponentMk i = c := rfl
              have hcj : H.connectedComponentMk j = c := hsame.symm
              by_cases hi : col i = col (root c)
              · have hj : col j ≠ col (root c) := hiff.mp hi
                simp only [hci, hcj, if_pos hi, if_neg hj, hpinv]
              · have hj : col j = col (root c) := by by_contra hj'; exact hi (hiff.mpr hj')
                simp only [hci, hcj, if_neg hi, if_pos hj]
                have hpcO : p (z c) ∈ standardOrdinary p := by
                  simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and]
                  exact fun h => (Finset.mem_sdiff.mp (hzO c)).2 ((standardExceptional_preserved p (z c)).mpr h)
                rw [goodMatchingLaw_pinv_eq_p_on_O hpcO, h2]
            · intro z1 _ z2 _ heq
              funext c
              have hc : H.connectedComponentMk (root c) = c :=
                (SimpleGraph.ConnectedComponent.mem_supp_iff c (root c)).mp (hroot c)
              have := congrFun heq (root c)
              simpa [mkBip, hc] using this
          have h13_nn : 0 ≤ 1 - 3 * (q : ℝ)⁻¹ := by
            have : 3 * (q : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hqpos]; linarith [show (3 : ℝ) ≤ q by exact_mod_cast hq3.le]
            linarith
          have hcard_c_le : Fintype.card H.ConnectedComponent ≤ m + 1 := by
            have := sum_component_card_supp_eq (m := m) (H := H)
            calc Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, (1 : ℕ) := by simp
              _ ≤ ∑ c : H.ConnectedComponent, Fintype.card c.supp :=
                Finset.sum_le_sum fun c _ => by
                  convert Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty)
              _ = m + 1 := this
          have hcast_ge : ((q : ℝ) - 3) ^ Fintype.card H.ConnectedComponent ≤ (goodY.card : ℝ) := by
            have h1 : ((q - 3 : ℕ) : ℝ) ^ Fintype.card H.ConnectedComponent ≤ (goodY.card : ℝ) := by
              exact_mod_cast hcard_ge
            rwa [Nat.cast_sub hq3.le] at h1
          have hlhs_eq : ((q : ℝ) - 3) ^ Fintype.card H.ConnectedComponent * ((q : ℝ)⁻¹) ^ (m + 1)
              = (1 - 3 * (q : ℝ)⁻¹) ^ Fintype.card H.ConnectedComponent * ((q : ℝ)⁻¹) ^ graphRank H := by
            have hm_eq : m + 1 = Fintype.card H.ConnectedComponent + graphRank H := by
              have : Fintype.card H.ConnectedComponent ≤ m + 1 := hcard_c_le
              unfold graphRank
              rw [Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
                Nat.card_eq_fintype_card (α := H.ConnectedComponent)]
              omega
            conv_lhs => arg 2; rw [hm_eq]
            rw [pow_add, ← mul_assoc, ← mul_pow]
            congr 1; congr 1; field_simp [hqpos.ne']
          calc (1 - 3 * (q : ℝ)⁻¹) ^ (m + 1) * ((q : ℝ)⁻¹) ^ graphRank H
              ≤ (1 - 3 * (q : ℝ)⁻¹) ^ Fintype.card H.ConnectedComponent * ((q : ℝ)⁻¹) ^ graphRank H := by
                apply mul_le_mul_of_nonneg_right _ (pow_nonneg hinv_pos.le _)
                exact pow_le_pow_of_le_one h13_nn (by linarith [hinv_pos]) hcard_c_le
            _ = ((q : ℝ) - 3) ^ Fintype.card H.ConnectedComponent * ((q : ℝ)⁻¹) ^ (m + 1) := hlhs_eq.symm
            _ ≤ (goodY.card : ℝ) * ((q : ℝ)⁻¹) ^ (m + 1) :=
                mul_le_mul_of_nonneg_right hcast_ge (pow_nonneg hinv_pos.le _)
            _ = _ := by
                have hgoal_eq : ∀ s : Finset (Fin (m + 1) → Fin q),
                    (∀ y, y ∈ s ↔ ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i)) →
                    (goodY.card : ℝ) * ((q : ℝ)⁻¹) ^ (m + 1) = (s.card : ℝ) * ((q : ℝ)⁻¹) ^ (m + 1) :=
                  fun s hs => by
                    have hseq : goodY = s := Finset.ext fun y => by
                      rw [hs y]; simp only [goodY, Finset.mem_filter, Finset.mem_univ, true_and]
                    rw [hseq]
                apply hgoal_eq
                intro y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hbern : 1 - 3 * ((m + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ ≤ (1 - 3 * (q : ℝ)⁻¹) ^ (m + 1) := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(3 * (q : ℝ)⁻¹) by
            have h3q : 3 * (q : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hqpos]; linarith [show (3 : ℝ) ≤ q by exact_mod_cast hq3.le]
            linarith) (m + 1)
          have hlhs : 1 - 3 * ((m + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ = 1 + ((m + 1 : ℕ) : ℝ) * -(3 * (q : ℝ)⁻¹) := by ring
          have hrhs : (1 - 3 * (q : ℝ)⁻¹) ^ (m + 1) = (1 + -(3 * (q : ℝ)⁻¹)) ^ (m + 1) := by ring
          rw [hlhs, hrhs]; exact h
        have hterm_le : ((q : ℝ)⁻¹) ^ graphRank H - rowGaugeBadProb P (constantRowLaw (m := m) w) H
            ≤ 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 := by
          have hpow5 : ((q : ℝ)⁻¹) ^ (graphRank H + 1) ≤ ((q : ℝ)⁻¹) ^ 5 :=
            pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
          have h1 : ((q : ℝ)⁻¹) ^ graphRank H - (1 - 3 * ((m + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ graphRank H
              = 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ (graphRank H + 1) := by rw [pow_succ]; ring
          have h2 : (1 - 3 * ((m + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ graphRank H
              ≤ rowGaugeBadProb P (constantRowLaw (m := m) w) H :=
            (mul_le_mul_of_nonneg_right hbern (pow_nonneg hinv_pos.le _)).trans hG_ge
          have h3 := mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ 3 * ((m + 1 : ℕ) : ℝ))
          linarith
        have hG_le : rowGaugeBadProb P (constantRowLaw (m := m) w) H ≤ ((q : ℝ)⁻¹) ^ graphRank H :=
          (rowGaugeBadProb_uniform_le_inv_pow_rank hm (by omega) P H).2
        dsimp [termDiff]; rw [if_pos hbip_keep]
        rcases Nat.even_or_odd T.card with hev | hoddT
        · rw [hev.neg_one_pow]; linarith
        · rw [hoddT.neg_one_pow]; linarith
      · -- Non-bipartite case: `termB = 0` and `0 ≤ termG ≤ 3 * q⁻⁵`.
        have hG_le3 : rowGaugeBadProb P (constantRowLaw (m := m) w) H
            ≤ 3 * ((q : ℝ)⁻¹) ^ (graphRank H + 1) := by
          rw [hbad_cov H]
          have hex_r : ∀ c : H.ConnectedComponent, ∃ v : Fin (m + 1), v ∈ c.supp := fun c =>
            let x := Classical.choice c.connected_toSimpleGraph.nonempty; ⟨x.1, x.2⟩
          choose root hroot using hex_r
          -- Some component `c0` is not bipartite.
          have hex_nb : ∃ c0 : H.ConnectedComponent, ¬ c0.toSimpleGraph.IsBipartite := by
            by_contra hall; push Not at hall
            let colC : ∀ c : H.ConnectedComponent, c.toSimpleGraph.Coloring (Fin 2) :=
              fun c => Classical.choice (hall c)
            apply hbip; refine ⟨SimpleGraph.Coloring.mk (fun v => colC (H.connectedComponentMk v)
              ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩) ?_⟩
            intro u v huv
            have hsame : H.connectedComponentMk u = H.connectedComponentMk v :=
              SimpleGraph.ConnectedComponent.sound huv.reachable
            have heq_v : (⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff (H.connectedComponentMk v) v).mpr rfl⟩ : (H.connectedComponentMk v).supp)
                = ⟨v, _⟩ := rfl
            have hadj : (H.connectedComponentMk u).toSimpleGraph.Adj
                ⟨u, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
                ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hsame.symm⟩ := huv
            have hv := (colC (H.connectedComponentMk u)).valid hadj
            have hcol_congr : ∀ (c1 c2 : H.ConnectedComponent) (hc : c1 = c2)
                (w : Fin (m + 1)) (hw1 : w ∈ c1.supp) (hw2 : w ∈ c2.supp),
                colC c1 ⟨w, hw1⟩ = colC c2 ⟨w, hw2⟩ := by
              rintro c1 _ rfl w _ _; rfl
            rw [hcol_congr _ _ hsame v _ _] at hv
            exact hv
          obtain ⟨c0, hc0_nb⟩ := hex_nb
          let goodY : Finset (Fin (m + 1) → Fin q) :=
            Finset.univ.filter (fun y => ∀ i j : Fin (m + 1), i.val < j.val → H.Adj i j → y j = p⁻¹ (y i))
          let rootsE : Finset (H.ConnectedComponent → Fin q) :=
            Finset.univ.filter (fun z => z c0 ∈ standardExceptional p)
          -- Every edge in a valid `y` satisfies `y v = p (y u) ∨ y v = p⁻¹ (y u)`.
          have hedge_step : ∀ y ∈ goodY, ∀ u v : Fin (m + 1), H.Adj u v →
              y v = p⁻¹ (y u) ∨ y v = p (y u) := fun y hy u v huv => by
            have hy' := (Finset.mem_filter.mp hy).2
            rcases lt_or_gt_of_ne (H.ne_of_adj huv) with h | h
            · exact Or.inl (hy' u v h huv)
            · right; have := hy' v u h huv.symm; rw [this]; simp
          -- For any valid `y`, `y (root c0) ∈ standardExceptional p` (else `{z, p z}` 2-colors `c0`!).
          have hroot_E : ∀ y ∈ goodY, y (root c0) ∈ standardExceptional p := fun y hy => by
            by_contra hnE
            have hzO : y (root c0) ∈ standardOrdinary p := by
              simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hnE
            have h2 : p (p (y (root c0))) = y (root c0) := by
              have := goodMatchingLaw_pow_two_on_O _ hzO
              simpa [pow_two, Equiv.Perm.mul_apply] using this
            have hpcO : p (y (root c0)) ∈ standardOrdinary p := by
              simp only [standardOrdinary, Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact fun h => hnE ((standardExceptional_preserved p _).mpr h)
            have hwalk_in : ∀ {u v : Fin (m + 1)}, H.Walk u v →
                (y u = y (root c0) ∨ y u = p (y (root c0))) →
                (y v = y (root c0) ∨ y v = p (y (root c0))) := by
              intro u v wk; induction wk with
              | nil => exact id
              | @cons a b d hadj _ ih =>
                intro ha; apply ih
                rcases ha with ha | ha <;> rcases hedge_step y hy a b hadj with hs | hs <;> rw [hs, ha]
                · right; exact goodMatchingLaw_pinv_eq_p_on_O hzO
                · right; rfl
                · left; rw [goodMatchingLaw_pinv_eq_p_on_O hpcO, h2]
                · left; exact h2
            apply hc0_nb
            refine ⟨⟨fun v => if y v.1 = y (root c0) then 0 else 1, ?_⟩⟩
            intro u v huv
            have hu_in : y u.1 = y (root c0) ∨ y u.1 = p (y (root c0)) := by
              have hr : H.Reachable (root c0) u.1 :=
                SimpleGraph.ConnectedComponent.exact (((SimpleGraph.ConnectedComponent.mem_supp_iff c0 (root c0)).mp (hroot c0)).trans
                  ((SimpleGraph.ConnectedComponent.mem_supp_iff c0 u.1).mp u.2).symm)
              obtain ⟨wk⟩ := hr; exact hwalk_in wk (Or.inl rfl)
            have hv_ne : y v.1 ≠ y u.1 := by
              rcases hedge_step y hy u.1 v.1 huv with hs | hs <;> rw [hs]
              · exact goodMatchingLaw_pinv_ne_self hgood _
              · exact goodMatchingLaw_p_ne_self hgood _
            have hv_in : y v.1 = y (root c0) ∨ y v.1 = p (y (root c0)) := by
              rcases hu_in with hu | hu <;> rcases hedge_step y hy u.1 v.1 huv with hs | hs <;> rw [hs, hu]
              · right; exact goodMatchingLaw_pinv_eq_p_on_O hzO
              · right; rfl
              · left; rw [goodMatchingLaw_pinv_eq_p_on_O hpcO, h2]
              · left; exact h2
            rcases hu_in with hu | hu <;> rcases hv_in with hv | hv
            · exact absurd (hv.trans hu.symm) hv_ne
            · have hpne : p (y (root c0)) ≠ y (root c0) := goodMatchingLaw_p_ne_self hgood _
              simp [hu, hv, hpne]
            · have hpne : p (y (root c0)) ≠ y (root c0) := goodMatchingLaw_p_ne_self hgood _
              simp [hu, hv, hpne]
            · exact absurd (hv.trans hu.symm) hv_ne
          -- Values on each component are determined by the value at its root.
          have hwalk_det : ∀ {y1 y2 : Fin (m + 1) → Fin q}, y1 ∈ goodY → y2 ∈ goodY →
              ∀ {u v : Fin (m + 1)}, H.Walk u v → y1 u = y2 u → y1 v = y2 v := by
            intro y1 y2 hy1 hy2 u v wk; induction wk with
            | nil => exact id
            | @cons a b d hadj _ ih =>
              intro ha; apply ih
              rcases lt_or_gt_of_ne (H.ne_of_adj hadj) with h | h
              · rw [(Finset.mem_filter.mp hy1).2 a b h hadj, (Finset.mem_filter.mp hy2).2 a b h hadj, ha]
              · have e1 := (Finset.mem_filter.mp hy1).2 b a h hadj.symm
                have e2 := (Finset.mem_filter.mp hy2).2 b a h hadj.symm
                exact p⁻¹.injective (e1.symm.trans (ha.trans e2))
          have hcard_le : goodY.card ≤ 3 * q ^ (Fintype.card H.ConnectedComponent - 1) := by
            have hroots_card : rootsE.card = 3 * q ^ (Fintype.card H.ConnectedComponent - 1) := by
              have : rootsE = Fintype.piFinset (fun c : H.ConnectedComponent =>
                  if c = c0 then standardExceptional p else Finset.univ) := by
                ext z; simp only [rootsE, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
                constructor
                · intro h c; by_cases hc : c = c0 <;> simp [hc, h]
                · intro h; simpa using h c0
              rw [this, Fintype.card_piFinset,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
              have hrest : ∏ c ∈ Finset.univ.erase c0,
                  (if c = c0 then standardExceptional p else Finset.univ).card
                  = q ^ (Fintype.card H.ConnectedComponent - 1) := by
                calc ∏ c ∈ Finset.univ.erase c0,
                      (if c = c0 then standardExceptional p else Finset.univ).card
                    = ∏ _c ∈ Finset.univ.erase c0, q :=
                      Finset.prod_congr rfl fun c hc => by
                        rw [if_neg (Finset.mem_erase.mp hc).1, Finset.card_univ, Fintype.card_fin]
                  _ = q ^ (Fintype.card H.ConnectedComponent - 1) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ]
              simp [hEcard, hrest]
            rw [← hroots_card]
            refine Finset.card_le_card_of_injOn (fun y c => y (root c)) ?_ ?_
            · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_E y hy⟩
            · intro y1 hy1 y2 hy2 heq
              funext v
              let c := H.connectedComponentMk v
              have hr : H.Reachable (root c) v := SimpleGraph.ConnectedComponent.exact
                (((SimpleGraph.ConnectedComponent.mem_supp_iff c (root c)).mp (hroot c)).trans
                 ((SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp
                   ((SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl)).symm)
              obtain ⟨wk⟩ := hr
              exact hwalk_det hy1 hy2 wk (congrFun heq c)
          have hcard_c_pos : 1 ≤ Fintype.card H.ConnectedComponent :=
            Fintype.card_pos_iff.mpr ⟨c0⟩
          have hpow_eq : (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1) * ((q : ℝ)⁻¹) ^ (m + 1)
              = ((q : ℝ)⁻¹) ^ (graphRank H + 1) := by
            have hm_eq : m + 1 = (Fintype.card H.ConnectedComponent - 1) + (graphRank H + 1) := by
              have hle : Fintype.card H.ConnectedComponent ≤ m + 1 := by
                have := sum_component_card_supp_eq (m := m) (H := H)
                calc Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, (1 : ℕ) := by simp
                  _ ≤ ∑ c : H.ConnectedComponent, Fintype.card c.supp :=
                    Finset.sum_le_sum fun c _ => by
                      convert Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty)
                  _ = m + 1 := this
              unfold graphRank
              rw [Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
                Nat.card_eq_fintype_card (α := H.ConnectedComponent)]
              omega
            conv_lhs => arg 2; rw [hm_eq]
            rw [pow_add]; field_simp [hqpos.ne']
            rw [← mul_pow, mul_one_div_cancel hqpos.ne', one_pow]
          have hgoal_le : ∀ s : Finset (Fin (m + 1) → Fin q),
              (∀ y, y ∈ s ↔ y ∈ goodY) →
              (s.card : ℝ) * ((q : ℝ)⁻¹) ^ (m + 1) ≤ 3 * ((q : ℝ)⁻¹) ^ (graphRank H + 1) := by
            intro s hs
            have hseq : s = goodY := Finset.ext hs
            rw [hseq]
            calc (goodY.card : ℝ) * ((q : ℝ)⁻¹) ^ (m + 1)
                ≤ (3 * (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)) * ((q : ℝ)⁻¹) ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg hinv_pos.le _)
              _ = 3 * ((q : ℝ)⁻¹) ^ (graphRank H + 1) := by rw [mul_assoc, hpow_eq]
          apply hgoal_le
          intro y
          simp only [goodY, Finset.mem_filter, Finset.mem_univ, true_and]
        have hG_nn : 0 ≤ rowGaugeBadProb P (constantRowLaw (m := m) w) H :=
          (rowGaugeBadProb_uniform_le_inv_pow_rank hm (by omega) P H).1
        have hpow5 : ((q : ℝ)⁻¹) ^ (graphRank H + 1) ≤ ((q : ℝ)⁻¹) ^ 5 :=
          pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
        have h3k : (3 : ℝ) * ((q : ℝ)⁻¹) ^ 5 ≤ 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          calc (3 : ℝ) * ((q : ℝ)⁻¹) ^ 5 = 3 * 1 * ((q : ℝ)⁻¹) ^ 5 := by ring
            _ ≤ 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 := by
                apply mul_le_mul_of_nonneg_right _ (pow_nonneg hinv_pos.le 5)
                linarith only [hm1]
        have hterm_eq : termDiff T = -((-1 : ℝ) ^ T.card * rowGaugeBadProb P (constantRowLaw (m := m) w) H) := by
          have hHeq : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))) = H := rfl
          dsimp only [termDiff]
          rw [hHeq, if_neg hbip]; ring
        rw [hterm_eq]
        rcases Nat.even_or_odd T.card with hev | hoddT
        · rw [hev.neg_one_pow]; linarith only [hG_nn, h3k, pow_nonneg hinv_pos.le 5]
        · rw [hoddT.neg_one_pow]; linarith only [hG_le3, hpow5, h3k]
    rw [if_pos hcard5]; linarith only [hG_bound, hnn4]
  -- Sum the per-term bounds over all `T ∈ (allEdges (m + 1)).powerset`.
  have hcard_mono : monoC4s.card ≤ Nat.choose (m + 1) 4 := by
    refine (Finset.card_image_le).trans_eq ?_
    simp [Finset.card_powersetCard, Fintype.card_fin]
  have hsum4 : ∑ T ∈ (allEdges (m + 1)).powerset, (if T ∈ monoC4s then 3 * ((q : ℝ)⁻¹) ^ 4 else 0)
      ≤ 3 * (Nat.choose (m + 1) 4 : ℝ) * ((q : ℝ)⁻¹) ^ 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hle : ((allEdges (m + 1)).powerset.filter (fun T => T ∈ monoC4s)).card ≤ monoC4s.card :=
      Finset.card_le_card fun T hT => (Finset.mem_filter.mp hT).2
    have hleR : (((allEdges (m + 1)).powerset.filter (fun T => T ∈ monoC4s)).card : ℝ)
        ≤ (Nat.choose (m + 1) 4 : ℝ) := by exact_mod_cast hle.trans hcard_mono
    have := mul_le_mul_of_nonneg_right hleR (by positivity : 0 ≤ 3 * ((q : ℝ)⁻¹) ^ 4)
    linarith
  have hsum5 : ∑ T ∈ (allEdges (m + 1)).powerset,
        (if 5 ≤ T.card then 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 else 0)
      ≤ 3 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Nat.choose (m + 1) 2) * ((q : ℝ)⁻¹) ^ 5 := by
    calc _ ≤ ∑ _T ∈ (allEdges (m + 1)).powerset, 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 :=
          Finset.sum_le_sum fun T _ => by split_ifs <;> [exact le_rfl; positivity]
      _ = (2 : ℝ) ^ (Nat.choose (m + 1) 2) * (3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5) := by
          simp [Finset.card_powerset, card_allEdges]
      _ = _ := by ring
  calc ∑ T ∈ (allEdges (m + 1)).powerset, termDiff T
      ≤ ∑ T ∈ (allEdges (m + 1)).powerset,
          ((if T ∈ monoC4s then 3 * ((q : ℝ)⁻¹) ^ 4 else 0)
            + (if 5 ≤ T.card then 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 else 0)) :=
        Finset.sum_le_sum hpt_bd
    _ = (∑ T ∈ (allEdges (m + 1)).powerset, (if T ∈ monoC4s then 3 * ((q : ℝ)⁻¹) ^ 4 else 0))
        + (∑ T ∈ (allEdges (m + 1)).powerset,
            (if 5 ≤ T.card then 3 * ((m + 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ 5 else 0)) :=
        Finset.sum_add_distrib
    _ ≤ _ := add_le_add hsum4 hsum5

/-- For sufficiently large odd `q`, `1 - G_k(q, 1) ≤ Acoef k * q⁻¹`. -/
theorem one_sub_Gk_one_le_Acoef_mul_inv (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q →
      1 - Gk k q 1 ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹ := by
  classical
  let C3 : ℝ := (2 : ℝ) ^ (Nat.choose k 2)
    + 3 * (Nat.choose k 4 : ℝ) + 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)
  let q0 : ℕ := max (2 * k + 3) (Nat.ceil C3 + 1)
  refine ⟨q0, le_max_left _ _, fun q hodd hq => ?_⟩
  have h2k : 2 * k + 3 ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have hinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hC3_le : C3 * (q : ℝ)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hqpos, one_mul]
    have : Nat.ceil C3 ≤ q := by have := le_trans (le_max_right _ _) hq; omega
    exact le_trans (Nat.le_ceil C3) (by exact_mod_cast this)
  have hsharp := Bk_sub_Gk_one_le_sharp hk hodd h2k
  -- Lower bound `Bk k q` by splitting `T.card = 0, 1, 2, ≥ 3`.
  have hBk_ge : 1 - (Acoef k : ℝ) * (q : ℝ)⁻¹ + ((q : ℝ)⁻¹) ^ 2 - (2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 3
      ≤ Bk k q := by
    rw [show Bk k q = bipPolynomial k (q : ℝ)⁻¹ from bk_eq_bipPolynomial_of_pos hinv_pos]
    unfold bipPolynomial
    let S := (allEdges k).powerset
    let S0 := S.filter (fun T => T.card = 0)
    let S1 := S.filter (fun T => T.card = 1)
    let S2 := S.filter (fun T => T.card = 2)
    let S3 := S.filter (fun T => 3 ≤ T.card)
    have hpart : S = S0 ∪ S1 ∪ S2 ∪ S3 := by
      ext T; simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hT
        by_cases h0 : T.card = 0
        · exact Or.inl (Or.inl (Or.inl ⟨hT, h0⟩))
        · by_cases h1 : T.card = 1
          · exact Or.inl (Or.inl (Or.inr ⟨hT, h1⟩))
          · by_cases h2 : T.card = 2
            · exact Or.inl (Or.inr ⟨hT, h2⟩)
            · exact Or.inr ⟨hT, by omega⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_union_left]; exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    rw [show (allEdges k).powerset = S from rfl, hpart,
      Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
    have h0 : ∑ T ∈ S0, (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
        then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0) = 1 := by
      have : S0 = {∅} := by
        ext T; simp only [S0, S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨Finset.empty_subset _, rfl⟩⟩
      rw [this, Finset.sum_singleton]
      have hbip : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsBipartite :=
        ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by intro a b h; simp at h)⟩
      rw [if_pos hbip, graphRank_eq_zero_of_empty']; simp
    have h1 : ∑ T ∈ S1, (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
        then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0)
        = -((Acoef k : ℝ) * (q : ℝ)⁻¹) := by
      have hbij : ∑ T ∈ S1, (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
            then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0)
          = ∑ e ∈ allEdges k,
          (if (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsBipartite
           then (-1 : ℝ) ^ ({e} : Finset (Sym2 (Fin k))).card
              * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))))
           else 0) := by
        symm; refine Finset.sum_bij (fun e _ => {e}) ?_ ?_ ?_ ?_
        · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he), Finset.card_singleton e⟩
        · intro e1 _ e2 _ h; exact Finset.singleton_injective h
        · intro T hT; obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
          exact ⟨e, (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.mem_singleton_self e), rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have h1term : ∀ e ∈ allEdges k,
          (if (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsBipartite
           then (-1 : ℝ) ^ ({e} : Finset (Sym2 (Fin k))).card
              * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))))
           else 0) = -((q : ℝ)⁻¹) := by
        intro e he
        have hbip : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))).IsBipartite := by
          rw [Finset.coe_singleton]
          exact isBipartite_fromEdgeSet_singleton' he
        rw [if_pos hbip, graphRank_fromEdgeSet_singleton' he, Finset.card_singleton]
        simp
      rw [Finset.sum_congr rfl h1term]
      rw [Finset.sum_const, nsmul_eq_mul, card_allEdges]
      have : (Nat.choose k 2 : ℝ) = (Acoef k : ℝ) := by
        congr 1; unfold Acoef; exact Nat.choose_two_right k
      rw [this]; ring
    have h2 : ((q : ℝ)⁻¹) ^ 2 ≤ ∑ T ∈ S2,
        (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
         then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0) := by
      have hterm : ∀ T ∈ S2, (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0)
          = ((q : ℝ)⁻¹) ^ 2 := by
        intro T hT
        have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hT2 : T.card = 2 := (Finset.mem_filter.mp hT).2
        have hnc : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard = 2 := by
          rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hT2]
        have hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsAcyclic :=
          isAcyclic_of_edgeSet_ncard_le_two hnc.le
        rw [if_pos (isBipartite_of_isAcyclic' hA), graphRank_eq_ncard_edgeSet_of_acyclic hA, hnc, hT2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_ge : 1 ≤ S2.card := by
        have hS2_eq : S2 = (allEdges k).powersetCard 2 := by ext T; simp [S2, S, Finset.mem_powersetCard]
        rw [hS2_eq, Finset.card_powersetCard, card_allEdges]
        exact Nat.choose_pos (by
          have : 6 ≤ Nat.choose k 2 := Nat.choose_le_choose 2 hk
          omega)
      have : (1 : ℝ) ≤ (S2.card : ℝ) := by exact_mod_cast hcard_ge
      nlinarith [sq_nonneg (q : ℝ)⁻¹]
    have h3 : -((2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 3) ≤ ∑ T ∈ S3,
        (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
         then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0) := by
      have hpt : ∀ T ∈ S3, -(((q : ℝ)⁻¹) ^ 3) ≤
          (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
           then (-1 : ℝ) ^ T.card * ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0) := by
        intro T hT
        have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hT3 : 3 ≤ T.card := (Finset.mem_filter.mp hT).2
        by_cases hbip : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
        · rw [if_pos hbip]
          have hr3 : 3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
            let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
            have hnc : G.edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub
            by_cases hA : G.IsAcyclic
            · rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, hnc]; exact hT3
            · obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
              have hne3 : c.length ≠ 3 := fun hl3 => by
                obtain ⟨col⟩ := hbip
                have a1 := col.valid (c.adj_getVert_succ (i := 0) (by omega))
                have a2 := col.valid (c.adj_getVert_succ (i := 1) (by omega))
                have a3 : G.Adj (c.getVert 2) (c.getVert 0) := by
                  have h := c.adj_getVert_succ (i := 2) (by omega)
                  have h3v : c.getVert (2 + 1) = c.getVert 0 := by
                    rw [show 2 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
                  rwa [h3v] at h
                have a3' := col.valid a3
                have h01 : col (c.getVert 0) ≠ col (c.getVert 1) := a1
                have h12 : col (c.getVert 1) ≠ col (c.getVert 2) := a2
                have h20 : col (c.getVert 2) ≠ col (c.getVert 0) := a3'
                have hle0 := (col (c.getVert 0)).isLt
                have hle1 := (col (c.getVert 1)).isLt
                have hle2 := (col (c.getVert 2)).isLt
                have hv01 : (col (c.getVert 0)).val ≠ (col (c.getVert 1)).val := fun h => h01 (Fin.ext h)
                have hv12 : (col (c.getVert 1)).val ≠ (col (c.getVert 2)).val := fun h => h12 (Fin.ext h)
                have hv20 : (col (c.getVert 2)).val ≠ (col (c.getVert 0)).val := fun h => h20 (Fin.ext h)
                omega
              have hl4 : 4 ≤ c.length := by have := hc.three_le_length; omega
              have hgr := length_sub_one_le_graphRank_of_isCycle hc
              have hce : c.length = c.edges.length := (SimpleGraph.Walk.length_edges c).symm
              change c.length - 1 ≤ graphRank G at hgr
              change 3 ≤ graphRank G
              omega
          have hpow : ((q : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) ≤ ((q : ℝ)⁻¹) ^ 3 :=
            pow_le_pow_of_le_one hinv_pos.le hinv_le1 hr3
          rcases Nat.even_or_odd T.card with hev | ho
          · rw [hev.neg_one_pow]; linarith [pow_nonneg hinv_pos.le 3, pow_nonneg hinv_pos.le (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))]
          · rw [ho.neg_one_pow]; linarith
        · rw [if_neg hbip]; linarith [pow_nonneg hinv_pos.le 3]
      calc -((2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 3)
          = -(S.card : ℝ) * ((q : ℝ)⁻¹) ^ 3 := by simp [S, Finset.card_powerset, card_allEdges]
        _ ≤ -(S3.card : ℝ) * ((q : ℝ)⁻¹) ^ 3 := by
            have hle : (S3.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            nlinarith [pow_nonneg hinv_pos.le 3]
        _ = ∑ _T ∈ S3, -(((q : ℝ)⁻¹) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hpt
    linarith
  have hpow4 : ((q : ℝ)⁻¹) ^ 4 ≤ ((q : ℝ)⁻¹) ^ 3 := pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
  have hpow5 : ((q : ℝ)⁻¹) ^ 5 ≤ ((q : ℝ)⁻¹) ^ 3 := pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by omega)
  have hsharp3 : Bk k q - Gk k q 1
      ≤ (3 * (Nat.choose k 4 : ℝ) + 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)) * ((q : ℝ)⁻¹) ^ 3 := by
    have h1 : 3 * (Nat.choose k 4 : ℝ) * ((q : ℝ)⁻¹) ^ 4 ≤ 3 * (Nat.choose k 4 : ℝ) * ((q : ℝ)⁻¹) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)
    have h2 : 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 5
        ≤ 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2) * ((q : ℝ)⁻¹) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow5 (by positivity)
    linarith
  have hC3_sq : C3 * ((q : ℝ)⁻¹) ^ 3 ≤ ((q : ℝ)⁻¹) ^ 2 := by
    calc C3 * ((q : ℝ)⁻¹) ^ 3 = (C3 * (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ 1 * ((q : ℝ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hC3_le (sq_nonneg _)
      _ = ((q : ℝ)⁻¹) ^ 2 := one_mul _
  dsimp [C3] at hC3_sq
  linarith
