/-
Copyright (c) 2026 MathPaper contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathPaper contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# MathPaper 入门示例

把光标放到某个 `by` 后面的策略上，VS Code 中的 Lean InfoView 会显示
这一刻的目标和已知条件。下面每个定理都只演示一种最基础的写法。
-/

@[expose] public section

namespace MathPaper.Tutorial

/-- `rfl`：等式两边按定义计算后相同。 -/
theorem tutorial_add_zero (n : ℕ) : n + 0 = n := by
  rfl

/-- `rw [h]`：用已知等式 `h` 重写目标。 -/
theorem tutorial_rewrite (a b : ℝ) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

/-- `exact`：直接给出与目标类型完全匹配的证明。 -/
theorem tutorial_exact (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp

/-- `positivity`：证明常见表达式的非负性。 -/
theorem tutorial_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by
  positivity

/-- `ring`：证明交换环中的代数恒等式。 -/
theorem tutorial_ring (x y : ℝ) :
    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring

/-- `linarith`：证明线性不等式或等式。 -/
theorem tutorial_linarith (x y : ℝ) (h : x ≤ y) : x + 1 ≤ y + 1 := by
  linarith

/-- `omega`：处理自然数和整数的线性算术。 -/
theorem tutorial_omega (n : ℕ) (hn : 10 ≤ n) : 5 ≤ n := by
  omega

/-- `induction`：归纳法。这个例子对 `n` 归纳，证明 `0 + n = n`。 -/
theorem tutorial_induction (n : ℕ) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]

-- 取消下面两行的注释，查看 Mathlib 中已有定理的类型：
-- #check Nat.add_comm
-- #check Real.exp_pos

/-
小练习（可以在本文件末尾复制一行，把 `by` 后面的内容换掉）：

1. `example (n : ℕ) : n + 0 = n := by ?_`
2. `example (a b : ℝ) (h : a = b) : a ^ 2 = b ^ 2 := by ?_`
3. `example (x : ℝ) : 0 ≤ x ^ 2 := by ?_`
-/

end MathPaper.Tutorial
