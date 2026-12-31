import MathPaper.UniformTuran.Section5Completion
import MathPaper.UniformTuran.Section5MainPositive

/-!
# Support reduction for Section 5

The paper discards colours of weight zero.  We start formalizing this
reduction by packaging the support subtype and transferring the probability
measure and the prescribed relations to it.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The positive colour support as a type. -/
abbrev SupportType (μ : γ → ℝ) := {a : γ // μ a ≠ 0}

/-- The restriction of a weight to its positive support. -/
noncomputable def supportWeight (μ : γ → ℝ) : SupportType μ → ℝ :=
  fun a => μ a.1

lemma supportWeight_isProbability {μ : γ → ℝ} (hμ : IsProbability μ) :
    IsProbability (supportWeight μ) := by
  classical
  constructor
  · intro a
    exact hμ.1 a.1
  · have hsub : (∑ a : SupportType μ, supportWeight μ a)
        = ∑ x ∈ (Finset.univ : Finset γ).filter (fun x => μ x ≠ 0), μ x := by
      symm
      exact Finset.sum_subtype ((Finset.univ : Finset γ).filter (fun x => μ x ≠ 0))
        (by intro x; simp) (fun x => μ x)
    rw [hsub, Finset.sum_filter]
    calc
      (∑ x : γ, if μ x ≠ 0 then μ x else 0) = ∑ x : γ, μ x := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : μ x = 0 <;> simp [hx]
      _ = 1 := hμ.2

/-- The prescribed relations restricted to the positive support. -/
noncomputable def supportRelations (μ : γ → ℝ) (R : PairRelations k γ) :
    PairRelations k (SupportType μ) := by
  classical
  exact fun i j => Finset.univ.filter (fun p : SupportType μ × SupportType μ =>
    (p.1.1, p.2.1) ∈ R i j)

lemma mem_supportRelations {μ : γ → ℝ} {R : PairRelations k γ} {i j : Fin k}
    {a b : SupportType μ} :
    (a, b) ∈ supportRelations μ R i j ↔ (a.1, b.1) ∈ R i j := by
  classical
  simp [supportRelations]

noncomputable def supportWordEquiv (μ : γ → ℝ) :
    (Fin k → SupportType μ) ≃ {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} where
  toFun u := ⟨fun i => (u i).1, fun i => (u i).2⟩
  invFun c := fun i => ⟨c.1 i, c.2 i⟩
  left_inv u := by funext i; rfl
  right_inv c := by rfl

lemma wordWeight_support_apply (μ : γ → ℝ) (u : Fin k → SupportType μ) :
    wordWeight (supportWeight μ) u
      = wordWeight μ (fun i => (u i).1) := by
  simp [wordWeight, supportWeight]

lemma sum_wordWeight_support (μ : γ → ℝ) :
    (∑ c : Fin k → γ, wordWeight μ c)
      = ∑ u : Fin k → SupportType μ, wordWeight (supportWeight μ) u := by
  classical
  let s : Finset (Fin k → γ) :=
    Finset.univ.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
  have hsub : (∑ c ∈ s, wordWeight μ c)
      = ∑ u : Fin k → SupportType μ, wordWeight (supportWeight μ) u := by
    rw [Finset.sum_subtype (p := fun c : Fin k → γ => ∀ i : Fin k, μ (c i) ≠ 0)
      s (by intro c; simp [s]) (fun c => wordWeight μ c)]
    symm
    refine Fintype.sum_equiv (supportWordEquiv μ)
      (fun u : Fin k → SupportType μ => wordWeight (supportWeight μ) u)
      (fun a => wordWeight μ a.1) ?_
    intro u
    exact wordWeight_support_apply μ u
  have hzero : (∑ c ∈ (Finset.univ : Finset (Fin k → γ)).filter
        (fun c => ¬ ∀ i : Fin k, μ (c i) ≠ 0), wordWeight μ c) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    have hnot : ¬ ∀ i : Fin k, μ (c i) ≠ 0 := (Finset.mem_filter.mp hc).2
    by_contra hw
    exact hnot ((wordWeight_ne_zero_iff μ c).mp hw)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin k → γ)) (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
    (wordWeight μ)
  rw [hzero, add_zero] at hsplit
  rw [show (∑ c : Fin k → γ, wordWeight μ c)
      = ∑ c ∈ (Finset.univ : Finset (Fin k → γ)), wordWeight μ c from rfl,
    ← hsplit]
  exact hsub

lemma goodWord_support_iff (μ : γ → ℝ) (R : PairRelations k γ)
    (u : Fin k → SupportType μ) :
    GoodWord R (fun i => (u i).1) ↔ GoodWord (supportRelations μ R) u := by
  classical
  unfold GoodWord
  constructor
  · intro h i j hij
    exact (mem_supportRelations).mpr (h i j hij)
  · intro h i j hij
    exact (mem_supportRelations).mp (h i j hij)

lemma eventProb_support_eq (μ : γ → ℝ) (R : PairRelations k γ) :
    eventProb μ (GoodWord R)
      = eventProb (supportWeight μ) (GoodWord (supportRelations μ R)) := by
  classical
  unfold eventProb
  let e : (Fin k → SupportType μ) ≃
      {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} := supportWordEquiv μ
  have hterm : ∀ u : Fin k → SupportType μ,
      (if GoodWord (supportRelations μ R) u
          then wordWeight (supportWeight μ) u else 0)
        = (if GoodWord R (e u).1 then wordWeight μ (e u).1 else 0) := by
    intro u
    have hw := wordWeight_support_apply μ u
    have hg := goodWord_support_iff μ R u
    by_cases h : GoodWord (supportRelations μ R) u
    · have hR : GoodWord R (e u).1 := by
        simpa [e, supportWordEquiv] using hg.mpr h
      have hw' : wordWeight (supportWeight μ) u = wordWeight μ (e u).1 := by
        simpa [e, supportWordEquiv] using hw
      simp [h, hR, hw']
    · have hR : ¬ GoodWord R (e u).1 := by
        intro hh
        exact h (by simpa [e, supportWordEquiv] using hg.mp hh)
      simp [h, hR]
  have hsum := Fintype.sum_equiv e
    (fun u : Fin k → SupportType μ =>
      if GoodWord (supportRelations μ R) u then wordWeight (supportWeight μ) u else 0)
    (fun c : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} =>
      if GoodWord R c.1 then wordWeight μ c.1 else 0)
    (fun u => hterm u)
  let s : Finset (Fin k → γ) :=
    Finset.univ.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
  have hsubtype : (∑ a : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0},
        if GoodWord R a.1 then wordWeight μ a.1 else 0)
      = ∑ c : Fin k → γ, if GoodWord R c then wordWeight μ c else 0 := by
    rw [← Finset.sum_subtype (p := fun c : Fin k → γ => ∀ i : Fin k, μ (c i) ≠ 0)
      s (by intro c; simp [s]) (fun c => if GoodWord R c then wordWeight μ c else 0)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : ∀ i : Fin k, μ (c i) ≠ 0
    · simp [s, hc]
    · have hw : wordWeight μ c = 0 := by
        by_contra h
        exact hc ((wordWeight_ne_zero_iff μ c).mp h)
      simp [s, hc, hw]
  rw [hsum, hsubtype]

lemma eventProb_support_eq_pred (μ : γ → ℝ)
    {Ps : (Fin k → SupportType μ) → Prop} {P : (Fin k → γ) → Prop}
    [DecidablePred Ps] [DecidablePred P]
    (hP : ∀ u : Fin k → SupportType μ, P (fun i => (u i).1) ↔ Ps u) :
    eventProb μ P = eventProb (supportWeight μ) Ps := by
  classical
  unfold eventProb
  let e : (Fin k → SupportType μ) ≃
      {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} := supportWordEquiv μ
  have hterm : ∀ u : Fin k → SupportType μ,
      (if Ps u
          then wordWeight (supportWeight μ) u else 0)
        = (if P (e u).1 then wordWeight μ (e u).1 else 0) := by
    intro u
    have hw := wordWeight_support_apply μ u
    have hg := hP u
    by_cases h : Ps u
    · have hR : P (e u).1 := by
        simpa [e, supportWordEquiv] using hg.mpr h
      have hw' : wordWeight (supportWeight μ) u = wordWeight μ (e u).1 := by
        simpa [e, supportWordEquiv] using hw
      simp [h, hR, hw']
    · have hR : ¬ P (e u).1 := by
        intro hh
        exact h (by simpa [e, supportWordEquiv] using hg.mp hh)
      simp [h, hR]
  have hsum := Fintype.sum_equiv e
    (fun u : Fin k → SupportType μ =>
      if Ps u then wordWeight (supportWeight μ) u else 0)
    (fun c : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} =>
      if P c.1 then wordWeight μ c.1 else 0)
    (fun u => hterm u)
  let s : Finset (Fin k → γ) :=
    Finset.univ.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
  have hsubtype : (∑ a : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0},
        if P a.1 then wordWeight μ a.1 else 0)
      = ∑ c : Fin k → γ, if P c then wordWeight μ c else 0 := by
    rw [← Finset.sum_subtype (p := fun c : Fin k → γ => ∀ i : Fin k, μ (c i) ≠ 0)
      s (by intro c; simp [s]) (fun c => if P c then wordWeight μ c else 0)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : ∀ i : Fin k, μ (c i) ≠ 0
    · simp [s, hc]
    · have hw : wordWeight μ c = 0 := by
        by_contra h
        exact hc ((wordWeight_ne_zero_iff μ c).mp h)
      simp [s, hc, hw]
  rw [hsum, hsubtype]

lemma condWeight_support_eq (μ : γ → ℝ)
    {Ps : (Fin k → SupportType μ) → Prop} {P : (Fin k → γ) → Prop}
    [DecidablePred Ps] [DecidablePred P]
    (hP : ∀ u : Fin k → SupportType μ,
      Ps u ↔ P (fun i => (u i).1))
    (v : Fin k) (a : SupportType μ) :
    condWeight (supportWeight μ) Ps v a = condWeight μ P v a.1 := by
  classical
  let L : Finset (Fin k → SupportType μ) :=
    Finset.univ.filter (fun u => u v = a)
  let F : Finset (Fin k → γ) :=
    Finset.univ.filter (fun c => c v = a.1)
  let Rset : Finset (Fin k → γ) :=
    F.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
  have hzero_term : ∀ c ∈ F, c ∉ Rset →
      (∏ i ∈ Finset.univ.erase v, μ (c i)) * (if P c then (1 : ℝ) else 0) = 0 := by
    intro c hcF hcR
    have hcvg : c v = a.1 := (Finset.mem_filter.mp hcF).2
    have hnot : ¬ ∀ i : Fin k, μ (c i) ≠ 0 := by
      intro hall
      exact hcR (Finset.mem_filter.mpr ⟨hcF, hall⟩)
    have hz : ∃ i : Fin k, μ (c i) = 0 := by
      by_contra h
      apply hnot
      intro i
      exact fun hhi => h ⟨i, hhi⟩
    rcases hz with ⟨i, hi⟩
    have hiv : i ≠ v := by
      intro h; subst i
      have hcv : μ (c v) = 0 := hi
      rw [hcvg] at hcv
      exact a.2 hcv
    have hmem : i ∈ Finset.univ.erase v := by simp [hiv]
    have hprod : (∏ j ∈ Finset.univ.erase v, μ (c j)) = 0 :=
      Finset.prod_eq_zero hmem hi
    simp [hprod]
  have hRsum : (∑ c ∈ Rset,
        (∏ i ∈ Finset.univ.erase v, μ (c i)) * (if P c then (1 : ℝ) else 0))
      = ∑ c ∈ F,
        (∏ i ∈ Finset.univ.erase v, μ (c i)) * (if P c then (1 : ℝ) else 0) := by
    have hRset_eq : Rset = F.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0) := rfl
    rw [hRset_eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hcF
    by_cases hall : ∀ i : Fin k, μ (c i) ≠ 0
    · simp [hall]
    · have hcRnot : c ∉ Rset := by
        intro hcR
        exact hall ((Finset.mem_filter.mp hcR).2)
      have hzero := hzero_term c hcF hcRnot
      simp [hall, hzero]
  have hbij : (∑ u ∈ L,
      (∏ i ∈ Finset.univ.erase v, supportWeight μ (u i))
        * (if Ps u then (1 : ℝ) else 0))
      = ∑ c ∈ Rset,
        (∏ i ∈ Finset.univ.erase v, μ (c i)) * (if P c then (1 : ℝ) else 0) := by
    refine Finset.sum_bij (fun u _ => fun i => (u i).1) ?_ ?_ ?_ ?_
    · intro u hu
      have huv : u v = a := (Finset.mem_filter.mp hu).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · simp
        · simpa using congrArg (fun x : SupportType μ => x.1) huv
      · intro i
        exact (u i).2
    · intro u₁ _ u₂ _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro c hcR
      have hcF : c ∈ F := (Finset.mem_filter.mp hcR).1
      have hall : ∀ i : Fin k, μ (c i) ≠ 0 := (Finset.mem_filter.mp hcR).2
      have hcv : c v = a.1 := (Finset.mem_filter.mp hcF).2
      refine ⟨fun i => ⟨c i, hall i⟩, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by exact Subtype.ext hcv⟩
      · rfl
    · intro u hu
      have hPs := hP u
      have hprod : (∏ i ∈ Finset.univ.erase v, supportWeight μ (u i))
          = ∏ i ∈ Finset.univ.erase v, μ ((u i).1) := by
        apply Finset.prod_congr rfl
        intro i _
        rfl
      rw [hprod]
      by_cases h : Ps u
      · have hP' : P (fun i => (u i).1) := hPs.mp h
        simp [h, hP']
      · have hP' : ¬ P (fun i => (u i).1) := fun hh => h (hPs.mpr hh)
        simp [h, hP']
  unfold condWeight
  change (∑ u ∈ L, (∏ i ∈ Finset.univ.erase v, supportWeight μ (u i))
      * (if Ps u then (1 : ℝ) else 0)) = ∑ c ∈ F, _
  rw [hbij, hRsum]

lemma fcond_support_eq (μ : γ → ℝ) (R : PairRelations k γ)
    {i j v : Fin k} {a : SupportType μ} :
    fcond (supportWeight μ) (supportRelations μ R) i j v a
      = fcond μ R i j v a.1 := by
  classical
  have hP : ∀ u : Fin k → SupportType μ,
      BadEdge (supportRelations μ R) i j u
        ↔ BadEdge R i j (fun t => (u t).1) := by
    intro u
    simp [BadEdge, mem_supportRelations]
  have h := condWeight_support_eq μ (Ps := BadEdge (supportRelations μ R) i j)
    (P := BadEdge R i j) (by intro u; exact hP u) v a
  unfold fcond condProb
  have ha : supportWeight μ a ≠ 0 := a.2
  simp [supportWeight, ha, h]

lemma delta_support_eq (μ : γ → ℝ) (R : PairRelations k γ) (i j : Fin k) :
    delta (supportWeight μ) (supportRelations μ R) i j = delta μ R i j := by
  unfold delta
  symm
  apply eventProb_support_eq_pred (μ := μ) (P := BadEdge R i j)
    (Ps := BadEdge (supportRelations μ R) i j)
  intro u
  simp [BadEdge, mem_supportRelations]

lemma edgeDelta_support_eq (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (e : Sym2 (Fin k)) :
    edgeDelta (supportWeight μ) (supportRelations μ R) h e = edgeDelta μ R h e := by
  induction e using Sym2.ind with
  | mk i j =>
      unfold edgeDelta Delta
      by_cases hij : i < j <;> simp [hij, delta_support_eq]

lemma totalDelta_support_eq (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    totalDelta (supportWeight μ) (supportRelations μ R) h = totalDelta μ R h := by
  unfold totalDelta
  apply Finset.sum_congr rfl
  intro e _
  exact edgeDelta_support_eq μ R h e

lemma auxArc_support_iff (μ : γ → ℝ) (R : PairRelations k γ) {hk : 0 < k}
    (x y : Fin (k - 1) × SupportType μ) :
    AuxArc hk (supportRelations μ R) x y
      ↔ AuxArc hk R (x.1, x.2.1) (y.1, y.2.1) := by
  classical
  unfold AuxArc
  by_cases hxy : x.1 ≤ y.1 <;> simp [hxy, mem_supportRelations]

lemma auxLoopless_support (μ : γ → ℝ) {R : PairRelations k γ} {hk : 0 < k}
    (hloop : AuxLoopless hk R) :
    AuxLoopless hk (supportRelations μ R) := by
  intro x hx
  apply hloop (x.1, x.2.1)
  exact (auxArc_support_iff μ R x x).mp hx

lemma auxTFree_support (μ : γ → ℝ) {R : PairRelations k γ} {hk : 0 < k} {r : ℕ}
    (hT : AuxTFree hk R r) :
    AuxTFree hk (supportRelations μ R) r := by
  intro ht
  apply hT
  rcases ht with ⟨f, hinj, harc⟩
  refine ⟨fun i => ((f i).1, (f i).2.1), ?_, ?_⟩
  · intro i j hij
    apply hinj
    apply Prod.ext
    · exact congrArg (fun z : Fin (k - 1) × γ => z.1) hij
    · apply Subtype.ext
      exact congrArg (fun z : Fin (k - 1) × γ => z.2) hij
  · intro i j hij
    exact (auxArc_support_iff μ R (f i) (f j)).mp (harc i j hij)

noncomputable def extendFromSupport (μ : γ → ℝ) (ν : SupportType μ → ℝ) : γ → ℝ :=
  fun a => if h : μ a ≠ 0 then ν ⟨a, h⟩ else 0

lemma extendFromSupport_apply_of_mem (μ : γ → ℝ) (ν : SupportType μ → ℝ)
    (a : SupportType μ) :
    extendFromSupport μ ν a.1 = ν a := by
  dsimp [extendFromSupport]
  rw [dif_pos a.2]

lemma extendFromSupport_isProbability (μ : γ → ℝ) (ν : SupportType μ → ℝ)
  (hν : IsProbability ν) : IsProbability (extendFromSupport μ ν) := by
  classical
  letI : Fintype (SupportType μ) := Subtype.fintype _
  constructor
  · intro a
    dsimp [extendFromSupport]
    by_cases ha : μ a = 0
    · have : ¬ μ a ≠ 0 := by intro h; exact h ha
      simp [this]
    · have hne : μ a ≠ 0 := ha
      simp [hne]
      exact hν.1 ⟨a, hne⟩
  · let s : Finset γ := (Finset.univ : Finset γ).filter (fun a => μ a ≠ 0)
    have hfilt : (∑ a ∈ s, extendFromSupport μ ν a)
        = ∑ a : γ, extendFromSupport μ ν a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [extendFromSupport]
      by_cases ha : μ a = 0 <;> simp [ha]
    have hsub := Finset.sum_subtype (p := fun a : γ => μ a ≠ 0) (F := this) s
      (by intro a; simp [s]) (fun a => extendFromSupport μ ν a)
    rw [hsub] at hfilt
    calc
      (∑ a : γ, extendFromSupport μ ν a)
          = ∑ a : SupportType μ, extendFromSupport μ ν a.1 := hfilt.symm
      _ = ∑ a : SupportType μ, ν a := by
        apply Finset.sum_congr rfl
        intro a _
        exact extendFromSupport_apply_of_mem μ ν a
      _ = 1 := hν.2

lemma wordWeight_extendFromSupport_apply (μ : γ → ℝ) (ν : SupportType μ → ℝ)
    (u : Fin k → SupportType μ) :
    wordWeight (extendFromSupport μ ν) (fun i => (u i).1) = wordWeight ν u := by
  unfold wordWeight
  apply Finset.prod_congr rfl
  intro i _
  exact extendFromSupport_apply_of_mem μ ν (u i)

lemma eventProb_extendFromSupport_eq (μ : γ → ℝ) (R : PairRelations k γ)
    (ν : SupportType μ → ℝ) :
    eventProb (extendFromSupport μ ν) (GoodWord R)
      = eventProb ν (GoodWord (supportRelations μ R)) := by
  classical
  unfold eventProb
  let e : (Fin k → SupportType μ) ≃
      {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} := supportWordEquiv μ
  have hterm : ∀ u : Fin k → SupportType μ,
      (if GoodWord (supportRelations μ R) u
          then wordWeight ν u else 0)
        = (if GoodWord R (e u).1
            then wordWeight (extendFromSupport μ ν) (e u).1 else 0) := by
    intro u
    have hw := wordWeight_extendFromSupport_apply μ ν u
    have hg := goodWord_support_iff μ R u
    by_cases h : GoodWord (supportRelations μ R) u
    · have hR : GoodWord R (e u).1 := by
        simpa [e, supportWordEquiv] using hg.mpr h
      have hw' : wordWeight ν u = wordWeight (extendFromSupport μ ν) (e u).1 := by
        simpa [e, supportWordEquiv] using hw.symm
      simp [h, hR, hw']
    · have hR : ¬ GoodWord R (e u).1 := by
        intro hh
        exact h (by simpa [e, supportWordEquiv] using hg.mp hh)
      simp [h, hR]
  have hsum := Fintype.sum_equiv e
    (fun u : Fin k → SupportType μ =>
      if GoodWord (supportRelations μ R) u then wordWeight ν u else 0)
    (fun c : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0} =>
      if GoodWord R c.1 then wordWeight (extendFromSupport μ ν) c.1 else 0)
    (fun u => hterm u)
  let s : Finset (Fin k → γ) :=
    Finset.univ.filter (fun c => ∀ i : Fin k, μ (c i) ≠ 0)
  have hsubtype : (∑ a : {c : Fin k → γ // ∀ i : Fin k, μ (c i) ≠ 0},
        if GoodWord R a.1 then wordWeight (extendFromSupport μ ν) a.1 else 0)
      = ∑ c : Fin k → γ,
          if GoodWord R c then wordWeight (extendFromSupport μ ν) c else 0 := by
    rw [← Finset.sum_subtype (p := fun c : Fin k → γ => ∀ i : Fin k, μ (c i) ≠ 0)
      s (by intro c; simp [s])
      (fun c => if GoodWord R c then wordWeight (extendFromSupport μ ν) c else 0)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : ∀ i : Fin k, μ (c i) ≠ 0
    · simp [s, hc]
    · have hw : wordWeight (extendFromSupport μ ν) c = 0 := by
        by_contra h
        have hall := (wordWeight_ne_zero_iff (extendFromSupport μ ν) c).mp h
        apply hc
        intro i
        by_contra hi
        apply hall i
        dsimp [extendFromSupport]
        simp [hi]
      simp [s, hc, hw]
  rw [hsum, hsubtype]

lemma hmax_support (μ : γ → ℝ) (R : PairRelations k γ)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R)) :
    ∀ ν : SupportType μ → ℝ, IsProbability ν →
      eventProb ν (GoodWord (supportRelations μ R))
        ≤ eventProb (supportWeight μ) (GoodWord (supportRelations μ R)) := by
  intro ν hν
  have hext := extendFromSupport_isProbability μ ν hν
  have hh := hmax (extendFromSupport μ ν) hext
  rw [eventProb_extendFromSupport_eq μ R ν] at hh
  rw [eventProb_support_eq μ R] at hh
  exact hh

set_option maxHeartbeats 8000000 in
theorem aux_partition_arcFree_of_isMax_large [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {r : ℕ}
    (hk : 4 ≤ k) (hqQ : Qk k ≤ r + 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * ((r + 1 : ℕ) : ℝ)⁻¹)
    (hhM : ((r + 1 : ℕ) : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (r + 2))
    (ht : 0 ≤ totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ ((r + 1 : ℕ) : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k (r + 1) - C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹
      ≤ eventProb μ (GoodWord R))
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    (hqlarge : gapConstant k C < ((r + 1 : ℕ) : ℝ)) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  have hk0 : 0 < k := by omega
  let μs : SupportType μ → ℝ := supportWeight μ
  let Rs : PairRelations k (SupportType μ) := supportRelations μ R
  have hμs : IsProbability μs := supportWeight_isProbability hμ
  have hMbound_s : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) →
      ∀ a : SupportType μ, μs a ≠ 0 → fcond μs Rs i j v a ≤ M := by
    intro i j v hij hv a ha
    dsimp [μs, Rs]
    rw [fcond_support_eq]
    exact hMbound i j v hij hv a.1 a.2
  have hloop_s : AuxLoopless hk0 Rs := auxLoopless_support μ hloop
  have hTfree_s : AuxTFree hk0 Rs (r + 2) := auxTFree_support μ hTfree
  have ht_s : 0 ≤ totalDelta μs Rs ((r + 1 : ℕ) : ℝ)⁻¹ := by
    dsimp [μs, Rs]
    rw [totalDelta_support_eq]
    exact ht
  have hd_s : Bk k (r + 1) - C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹
      ≤ eventProb μs (GoodWord Rs) := by
    dsimp [μs, Rs]
    rw [← eventProb_support_eq μ R]
    exact hd
  have hmax_s := hmax_support μ R hmax
  have hpos_s : ∀ a : SupportType μ, μs a ≠ 0 := by
    intro a
    dsimp [μs, supportWeight]
    exact a.2
  haveI : Nonempty (SupportType μ) := by
    by_contra h
    have hzero : ∀ a : γ, μ a = 0 := by
      intro a
      by_contra hne
      exact h ⟨⟨a, hne⟩⟩
    have hsum0 : (∑ a : γ, μ a) = 0 := Finset.sum_eq_zero (fun a _ => hzero a)
    rw [hμ.2] at hsum0
    norm_num at hsum0
  obtain ⟨rpart_s, hfree_s⟩ :=
    aux_partition_arcFree_of_isMax_positive_large (γ := SupportType μ)
      hμs hk hqQ hM0 hM1 hMle hhM hMbound_s hloop_s hTfree_s ht_s hqbig hC hd_s
      hpos_s hmax_s hqlarge
  let rpart : Fin (k - 1) × γ → Fin (r + 1) := fun x =>
    if hx : μ x.2 ≠ 0 then rpart_s (x.1, ⟨x.2, hx⟩) else 0
  refine ⟨rpart, ?_⟩
  intro x y hx hy hxy harc
  have hx' : μ x.2 ≠ 0 := hx
  have hy' : μ y.2 ≠ 0 := hy
  dsimp [rpart] at hxy
  rw [dif_pos hx', dif_pos hy'] at hxy
  let xs : Fin (k - 1) × SupportType μ := (x.1, ⟨x.2, hx'⟩)
  let ys : Fin (k - 1) × SupportType μ := (y.1, ⟨y.2, hy'⟩)
  have hxs : μs xs.2 ≠ 0 := by
    dsimp [xs, μs, supportWeight]
    exact hx'
  have hys : μs ys.2 ≠ 0 := by
    dsimp [ys, μs, supportWeight]
    exact hy'
  have hnot := hfree_s xs ys hxs hys hxy
  apply hnot
  exact (auxArc_support_iff μ R xs ys).mpr (by simpa [xs, ys] using harc)

end UniformTuran
