/-
Copyright (c) 2026 MathPaper contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathPaper contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
This is the first place to put definitions and lemmas for the paper.
The example below checks that the pinned Mathlib build and its tactics are usable.
-/

@[expose] public section

theorem mathlib_smoke_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by
  positivity
