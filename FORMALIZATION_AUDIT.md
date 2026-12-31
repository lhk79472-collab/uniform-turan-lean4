# 《Uniform Turán densities of graph suspensions》Lean 4 形式化一致性审计报告（最终版）

> **说明**：本报告反映 2026-12-29 完成全篇无死角形式化与全量核验后的最终一致状态。所有源码链接均为仓库内相对路径，可直接用于 GitHub / Zenodo / arXiv 归档。

## 1. 审计范围与方法

- **对应论文**：*Uniform Turán densities of graph suspensions*（`Uniform_Turan_Suspension.tex`，2954 行）
- **Lean 工程**：根目录 [MathPaper.lean](MathPaper.lean)，源码目录 `MathPaper/UniformTuran/`
- **工具链与依赖**：Lean `v4.37.1`（`lean-toolchain`），Mathlib `v4.37.1`（`lakefile.toml`、`lake-manifest.json`）
- **工程规模**：`MathPaper.lean` 及其精确传递导入闭包共 **170 个 `.lean` 模块**（`MathPaper.lean` + `MathPaper/` 下 169 个文件），总计 **113,084 行** Lean 代码
- **核验方法**：
  1. 逐节比对论文 TeX 原文与 Lean 源码的定义、量词、假设与结论；
  2. 执行 `$env:LEAN_NUM_THREADS=1; lake env lean 'MathPaper.lean'` 验证根文件编译；
  3. 检查全部 170 个导入模块的 `.olean` 传递新鲜度；
  4. 去注释后扫描全部 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`@[implemented_by]`、`@[extern]`；
  5. 通过 `import MathPaper` 对全部 **36 条核心定理** 运行 `#check` 与 `#print axioms`。

---

## 2. 论文结果 ↔ Lean 定理 ↔ 文件/行号 ↔ 最终状态总表

### 2.1 主定理、推论与第 8 节局部比较

| 论文结果 | Lean 定理 | 文件与行号 | 状态 | 外部公理依赖 |
| --- | --- | --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `UniformTuran.thm_main` → `thm_main_holds` | [Statements.lean](MathPaper/UniformTuran/Statements.lean#L25) → [TheoremMain.lean](MathPaper/UniformTuran/TheoremMain.lean#L810) | **确认通过** | `directed_turan_unweighted`, `thm_palette` |
| Corollary 1.2 (`cor:loss`) | `UniformTuran.cor_loss` | [AsymptoticLoss.lean](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794) | **确认通过** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`thm:general`, 一般阈值 $Q_k$) | `UniformTuran.thm_general` → `thm_general_holds` | [Statements.lean](MathPaper/UniformTuran/Statements.lean#L42) → [TheoremGeneral.lean](MathPaper/UniformTuran/TheoremGeneral.lean#L536) | **确认通过** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`thm:general`, $k=4,5,6$ 小参数表) | `UniformTuran.thm_general_small` → `thm_general_small_holds` | [Statements.lean](MathPaper/UniformTuran/Statements.lean#L50) → [TheoremGeneralSmall.lean](MathPaper/UniformTuran/TheoremGeneralSmall.lean#L17) | **确认通过** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.4 (`thm:DP`) | `UniformTuran.thm_DP` | [DualDP.lean](MathPaper/UniformTuran/DualDP.lean#L3032) | **确认通过** | 无（仅标准公理） |
| Thm 1.4 后续推论（非最终多项式 / 严格大于归一化 DP） | `dualDPColorFunction_not_eventually_polynomial`、`odd_density_strictly_gt_dualDP_normalized` | [AsymptoticLoss.lean](MathPaper/UniformTuran/AsymptoticLoss.lean#L1908), [L1967](MathPaper/UniformTuran/AsymptoticLoss.lean#L1967) | **确认通过** | 前者仅标准公理；后者继承 `thm_main` |
| Corollary `cor:degree` (Sec 9.2) | `UniformTuran.cor_degree` | [AlgebraicDegree.lean](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473) | **确认通过** | `directed_turan_unweighted`, `thm_palette` |
| Corollary `cor:unimarg` (Sec 10) | `UniformTuran.cor_unimarg` | [UniformMarginals.lean](MathPaper/UniformTuran/UniformMarginals.lean#L308) | **确认通过** | 无（仅标准公理） |
| Lemma 8.1 (`lem:local`) | `UniformTuran.standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | **确认通过** | 无（仅标准公理） |

### 2.2 主体核心引理与备注（Sections 2–9）

| 论文结果 | Lean 名称 | 文件与行号 | 状态 | 说明 |
| --- | --- | --- | --- | --- |
| Theorem 2.1 (`thm:palette`, 外部引用 [LSWZ]) | `axiom thm_palette` | [PaletteTheorem.lean](MathPaper/UniformTuran/PaletteTheorem.lean#L28) | **外部文献公理** | 论文引用的外部定理 [LSWZ, Thm 1.4] |
| Sec 2.2 加权调色板定理 | `theorem thm_palette_weighted` | [Weighted.lean](MathPaper/UniformTuran/Weighted.lean#L194) | **确认通过（已证）** | 已由 `thm_palette` 经颜色克隆与有理逼近严格证出 |
| Lemma 2.2 (`lem:free`) | `pairClosure_admissible` + `density_le_pairClosurePalette` + `auxLoopless_of_admissible` + `auxTFree_of_admissible` | [PairClosure.lean](MathPaper/UniformTuran/PairClosure.lean#L14), [Palette.lean](MathPaper/UniformTuran/Palette.lean#L86), [Free.lean](MathPaper/UniformTuran/Free.lean#L64), [TFree.lean](MathPaper/UniformTuran/TFree.lean#L144) | **确认通过** | 四部分完整覆盖 |
| Lemma 2.3 (`lem:polynomial`) | `bk_eq_bipPolynomial_of_pos` + `eq_asymptotic_Bk` | [ForestPolynomialExtend.lean](MathPaper/UniformTuran/ForestPolynomialExtend.lean#L69), [AsymptoticLoss.lean](MathPaper/UniformTuran/AsymptoticLoss.lean#L1691) | **确认通过** | 含多项式恒等式与前四项系数 |
| Remark 2.4 (`rem:fourperm`) | `UniformTuran.rem_fourperm` | [AppendixACoupling.lean](MathPaper/UniformTuran/AppendixACoupling.lean#L1224) | **确认通过** | 仅标准公理 |
| Remark 2.5 (`rem:small`, $q=1$) | `UniformTuran.rem_small_q1` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L71) | **确认通过** | 仅依赖 `thm_palette` |
| Remark 2.5 (`rem:small`, $k=3$ 回拉) | `UniformTuran.rem_small_k3_pullback` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L137) | **确认通过** | 仅依赖 `thm_palette` |
| Remark 2.5 (`rem:small`, $k=3$ 下界) | `UniformTuran.rem_small_k3_lower` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L385) | **确认通过** | 仅依赖 `thm_palette` |
| Lemma 3.1 (`lem:weights`) | `weights_bound` + `weights_bound_exists` | [Weights.lean](MathPaper/UniformTuran/Weights.lean#L279), [WeightsExists.lean](MathPaper/UniformTuran/WeightsExists.lean#L43) | **确认通过** | 含最大值存在性与 $M = k(1-d)$ 界 |
| 无权有向 Turán 引理（外部引用 [LW, Lemma 6]） | `axiom directed_turan_unweighted` | [LayerDefects.lean](MathPaper/UniformTuran/LayerDefects.lean#L41) | **外部文献公理** | 精确收窄至无权版本（定义于 `Fin n`） |
| Eq. (3.2) (`eq:CW`, 加权有向 Turán 不等式) | `theorem directed_turan_weighted` | [LayerDefects.lean](MathPaper/UniformTuran/LayerDefects.lean#L55) | **确认通过（已证）** | 已由 `directed_turan_unweighted` 经正支撑克隆与有理逼近严格证出 |
| Lemma 3.2 (`lem:one-variance`) | `one_variance` | [Defects.lean](MathPaper/UniformTuran/Defects.lean#L160) | **确认通过** | 含方差界 $4M\eta$ |
| Lemma 3.3 (`lem:variance`) | `variance_bound` | [VarianceMain.lean](MathPaper/UniformTuran/VarianceMain.lean#L122) | **确认通过** | 常数 $24k-56$ 精确一致 |
| Lemma 4.1 (`lem:core-extension`) | `core_extension` | [CoreExtensionMain.lean](MathPaper/UniformTuran/CoreExtensionMain.lean#L23) | **确认通过** | |
| Lemma 4.2 (`lem:bip-completion`) | `bip_completion` | [BipCompletion.lean](MathPaper/UniformTuran/BipCompletion.lean#L263) | **确认通过** | |
| Lemma 4.3 (`lem:odd-reduction`) | `odd_reduction_of_containsTriangle` / `odd_reduction_triangleFree` | [OddReduction.lean](MathPaper/UniformTuran/OddReduction.lean#L214), [L232](MathPaper/UniformTuran/OddReduction.lean#L232) | **确认通过** | |
| Proposition 4.4 (`prop:closure`) | `closure_master` | [BipRankBound.lean](MathPaper/UniformTuran/BipRankBound.lean#L283) | **确认通过** | |
| Lemma 4.5 (`lem:all-forests`) | `forest_taylor` + `forest_taylor_general` | [ForestCenteredMoment.lean](MathPaper/UniformTuran/ForestCenteredMoment.lean#L536), [ForestFunctionalExpansion.lean](MathPaper/UniformTuran/ForestFunctionalExpansion.lean#L40) | **确认通过** | |
| Lemma 4.6 (`lem:functional-expansion`) | `functional_expansion_of_sum_identities` + `bkPrime_bound_of_polynomial` + `Jk_le` | [ForestFunctionalExpansion.lean](MathPaper/UniformTuran/ForestFunctionalExpansion.lean#L294), [ForestDerivativeBound.lean](MathPaper/UniformTuran/ForestDerivativeBound.lean#L94), [ForestJkBound.lean](MathPaper/UniformTuran/ForestJkBound.lean#L18) | **确认通过** | |
| Proposition 4.7 (`prop:general-penalty`) | `general_penalty` / `general_penalty_half_complete` | [FinalPenalty.lean](MathPaper/UniformTuran/FinalPenalty.lean#L97), [L435](MathPaper/UniformTuran/FinalPenalty.lean#L435) | **确认通过** | |
| Lemma 4.8 (`lem:penalty`) | `defect_weighted_sum_le_complete` | [Section5DefectBound.lean](MathPaper/UniformTuran/Section5DefectBound.lean#L108) | **确认通过** | |
| Lemma 5.1 (`lem:partition`) | `aux_partition_arcFree_of_isMax_large` | [Section5SupportReduction.lean](MathPaper/UniformTuran/Section5SupportReduction.lean#L501) | **确认通过** | |
| Section 5 克隆反例 | `UniformTuran.rem_sec5_cloning_counterexample` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L598) | **确认通过** | 仅标准公理 |
| Lemma 6.1 (`lem:irreducible`) | `pairFailureCharge_ge_three` + `near_identityMixture_of_charge_le` + `identity_near_mixture_of_charge_le` | [Section7Universal.lean](MathPaper/UniformTuran/Section7Universal.lean#L318), [Section6NearEquality.lean](MathPaper/UniformTuran/Section6NearEquality.lean#L194), [Section6Rigidity.lean](MathPaper/UniformTuran/Section6Rigidity.lean#L1137) | **确认通过** | 已清除全部 `native_decide` |
| Lemma 7.1 (`lem:universal`) | `universal_windowFunctional_ge_three` | [Section7Universal.lean](MathPaper/UniformTuran/Section7Universal.lean#L2428) | **确认通过** | 已清除全部 `native_decide` |
| Lemma 7.2 (`lem:window`) | `windowRigidity_of_windowFunctional_unconditional` + `exists_standardTemplateChain_of_seq` | [Section7Window.lean](MathPaper/UniformTuran/Section7Window.lean#L12621), [WindowGluing.lean](MathPaper/UniformTuran/WindowGluing.lean#L1821) | **确认通过** | `paperTestCount_eq_table` 已改为纯内核 `decide` |
| Lemma 8.1 (`lem:local`) | `StandardTemplateLocalComparisonTarget` / `standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean](MathPaper/UniformTuran/Section7LocalMain.lean#L381), [L409](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | **确认通过** | 仅标准公理 |
| Section 9 权重优化 | `odd_weight_opt_exists` | [OddWeightOpt.lean](MathPaper/UniformTuran/OddWeightOpt.lean#L1278) | **确认通过** | |
| Section 9.1 `G_k(q, 1)` 显式公式 | `UniformTuran.sec9_1_Gk_one_formulas` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L788) | **确认通过** | 仅标准公理 |
| Section 9.1 `k = 4` `Ψ` 性质 | `UniformTuran.sec9_1_k4_Psi` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L842) | **确认通过** | 仅标准公理 |
| Section 9.1 `k = 5` 四次方程 | `UniformTuran.sec9_1_k5_quartic` | [RemarksAndSmall.lean](MathPaper/UniformTuran/RemarksAndSmall.lean#L955) | **确认通过** | 仅标准公理 |

### 2.3 附录 A（A.1 `k=4`、A.2 `k=5`、A.3 `k=6` 全部精确结果）

| 论文结果 | Lean 定理 | 文件与行号 | 状态 | 说明 |
| --- | --- | --- | --- | --- |
| Lemma A.1 (`lem:forest`) | `UniformTuran.lem_forest_k4_sharp` | [AppendixACoupling.lean](MathPaper/UniformTuran/AppendixACoupling.lean#L262) | **确认通过** | 严格对应 `M ≤ 1/3` 且保留 `-(1-3M)τ`；仅标准公理 |
| Lemma A.2 (`lem:moments`) | `I2_le_sharp` + `K_ge_k4` + `P_ge_k4` | [SmallShared.lean](MathPaper/UniformTuran/SmallShared.lean#L894), [SmallK4.lean](MathPaper/UniformTuran/SmallK4.lean#L654), [L1066](MathPaper/UniformTuran/SmallK4.lean#L1066) | **确认通过** | 三个不等式系数与论文完全一致；仅标准公理 |
| Proposition A.3 (`prop:penalty`) | `UniformTuran.prop_penalty` | [AppendixACoupling.lean](MathPaper/UniformTuran/AppendixACoupling.lean#L333) | **确认通过** | 已作为公开定理精确导出（`M ≤ 1/3`, `M ≤ 24h`）；仅依赖 `directed_turan_unweighted` |
| Proposition A.4 (`prop:coupling`) 及 `Z` 期望形式 | `prop_coupling` + `prop_coupling_Z` | [AppendixACoupling.lean](MathPaper/UniformTuran/AppendixACoupling.lean#L1568), [L1645](MathPaper/UniformTuran/AppendixACoupling.lean#L1645) | **确认通过** | 仅标准公理（零 `native_decide`） |
| Lemma A.5 (`lem:k5-closure`) | `UniformTuran.lem_k5_closure` | [DualDP.lean](MathPaper/UniformTuran/DualDP.lean#L2961) | **确认通过** | 已公开导出精确系数 `(15/2)M + (241/10)M^2` 与 `4M`；仅标准公理 |
| Lemma A.6 (`lem:k5-forests`) | `UniformTuran.lem_k5_forests` | [AppendixAK5Exact.lean](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1336) | **确认通过** | 含精确森林权重分解与误差项；仅标准公理 |
| Proposition A.7 (`prop:k5-penalty`) | `UniformTuran.prop_k5_penalty` | [AppendixAK5Exact.lean](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1571) | **确认通过** | 精确惩罚命题；仅依赖 `directed_turan_unweighted` |
| Lemma A.8 (`lem:six-counts`) | `UniformTuran.lem_six_counts` | [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1365) | **确认通过** | 纯内核 `decide`（16 组 × 2048 掩码，14 路打包计数），零 `native_decide` |
| Appendix A.3 `J_6(M)` 精确式 | `UniformTuran.Jk_6_exact` | [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1475) | **确认通过** | `7 + 192 M + 2678 M^2 + (60620/3) M^3` |
| Lemma A.9 (`lem:k6-estimates`) | `UniformTuran.lem_k6_estimates` | [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1493) | **确认通过** | 精确闭包与泛函估计；仅标准公理 |
| Appendix A.3 `Lambda6` 与精确惩罚 | `UniformTuran.Lambda6`、`Lambda6_150000_lt`、`k6_penalty_exact` | [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1653-L1663) | **确认通过** | 精确惩罚定理；仅依赖 `directed_turan_unweighted` |

### 2.4 第 11 节与附录 B

| 论文内容 | Lean 定理 | 文件与行号 | 状态 |
| --- | --- | --- | --- |
| Section 11 (`q = 3` 下界) | `UniformTuran.sec11_q3_lower_bound` | [Section11Remarks.lean](MathPaper/UniformTuran/Section11Remarks.lean#L304) | **确认通过**（仅依赖 `thm_palette`） |
| Section 11 (`q = 3, k = 4` 对比) | `UniformTuran.sec11_q3_k4_comparison` | [Section11Remarks.lean](MathPaper/UniformTuran/Section11Remarks.lean#L334) | **确认通过**（仅标准公理） |
| Appendix B.1 置换计数公式 | `UniformTuran.appendixB1_perm_count` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L496) | **确认通过**（仅标准公理） |
| Appendix B.1 偶数极大 | `UniformTuran.appendixB1_even_max` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L607) | **确认通过**（仅标准公理） |
| Appendix B.1 奇数极大 | `UniformTuran.appendixB1_odd_max` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L656) | **确认通过**（仅标准公理） |
| Appendix B.2 循环移位计数 | `UniformTuran.appendixB2_cyclic_shift` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L841) | **确认通过**（仅标准公理） |
| Appendix B.2 普通移位计数 | `UniformTuran.appendixB2_ordinary_shift` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L1135) | **确认通过**（仅标准公理） |
| Appendix B.3 `k = 5, q = 4` 有限检查 | `UniformTuran.appendixB3_k5_q4_check` | [AppendixBCounts.lean](MathPaper/UniformTuran/AppendixBCounts.lean#L1870) | **确认通过**（仅标准公理） |

> 论文第 11 节中的开放问题讨论本质上不属于形式命题，不纳入定理清单。

---

## 3. 顶层定理 `#check` 完整类型核对

通过 `import MathPaper` 与 `lake env lean --stdin` 核对的主要顶层签名如下：

1. **`UniformTuran.thm_main`**（[Statements.lean](MathPaper/UniformTuran/Statements.lean#L25)，直接引用 `thm_main_holds k hk`）：
   ```lean
   ∀ (k : ℕ), 4 ≤ k → ∃ q0,
     ∀ {β : Type u_1} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
       (∃ u v, F.Adj u v) → q0 ≤ qOf F →
         (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) ∧
         (Odd (qOf F) →
           ∃ xstar,
             IsOddMaximizer k (qOf F) xstar ∧
             xstar ∈ Set.Icc (1 / 2) (3 / 2) ∧
             stationaryEquation k (qOf F) xstar ∧
             uniformTuránDensity k (suspension F k) = Gk k (qOf F) xstar ∧
             (∀ x ∈ Set.Icc (1 / 2) (3 / 2), stationaryEquation k (qOf F) x → x = xstar) ∧
             ∀ (x : ℝ), 0 ≤ x → Gk k (qOf F) x = Gk k (qOf F) xstar → x = xstar)
   ```
   - 量词顺序：`k` → `4 ≤ k` → `∃ q0`（不依赖 `F`）→ 对任意有边有限简单图 `F`（`q0 ≤ qOf F`），与论文完全一致。
   - 偶/奇分支分别对应 `Bk k (qOf F)` 与 `Gk k (qOf F) xstar`；`xstar` 的极大值、区间、驻点方程、密度等式与两类唯一性均完备。

2. **`UniformTuran.thm_general`**（[Statements.lean](MathPaper/UniformTuran/Statements.lean#L42)，直接引用 `thm_general_holds k hk`）：
   ```lean
   ∀ (k : ℕ), 4 ≤ k →
     ∀ {β : Type u_1} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
       (∃ u v, F.Adj u v) → Qk k ≤ qOf F →
         uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
         (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F))
   ```

3. **`UniformTuran.thm_general_small`**（[Statements.lean](MathPaper/UniformTuran/Statements.lean#L50)，直接引用 `thm_general_small_holds k hk`）：
   ```lean
   ∀ (k : ℕ), k = 4 ∨ k = 5 ∨ k = 6 →
     ∀ {β : Type u_1} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
       (∃ u v, F.Adj u v) → explicitThreshold k ≤ qOf F →
         uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
         (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F))
   ```
   - `explicitThreshold` 取值 `4 => 1300, 5 => 8400, 6 => 150000`，与论文表格一致。

4. **`UniformTuran.thm_DP`**（[DualDP.lean](MathPaper/UniformTuran/DualDP.lean#L3032)）：
   ```lean
   ∀ (k : ℕ), 4 ≤ k →
     (∀ q : ℕ, Even q → 8 * 2 ^ k.choose 2 ≤ q → ↑(dualDPColorFunction k q) = Pj k ↑q) ∧
     (k = 5 → ∀ q : ℕ, Even q → 10 ≤ q → ↑(dualDPColorFunction 5 q) = Pj 5 ↑q) ∧
     ∃ q0, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q → ↑(dualDPColorFunction k q) = Wk k q 1
   ```

5. **`UniformTuran.cor_loss`**（[AsymptoticLoss.lean](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794)）：
   - 四个合取项精确对应 `eq:loss`、`eq:xstar`、`eq:gain`、`eq:asymptotic`。

6. **`UniformTuran.cor_degree`**（[AlgebraicDegree.lean](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473)）：
   - 三元组精确对应 `(k, p, r, d) = (4, 7, 0, 3), (5, 5, 2, 4), (6, 7, 5, 5)`。

7. **`UniformTuran.cor_unimarg`**（[UniformMarginals.lean](MathPaper/UniformTuran/UniformMarginals.lean#L308)）：
   - 参数 `m : ℕ, 3 ≤ m` 对应 $k = m+1 \ge 4$，给出均匀边缘分布下 `eventProb μ (GoodWord (R_id m q))` 的精确上界与可达性。

8. **`UniformTuran.standardTemplateLocalComparisonTarget_holds`**（[Section7LocalMain.lean](MathPaper/UniformTuran/Section7LocalMain.lean#L409)）：
   - 证明 `StandardTemplateLocalComparisonTarget`（[Section7LocalMain.lean](MathPaper/UniformTuran/Section7LocalMain.lean#L381)），完整给出
     $$d(\mu_n) \le d(\nu_{0,n}) - \left(\tfrac12 - \varepsilon\right)X_0 - (1-\varepsilon)q_n^{-3}R_n.$$

---

## 4. 核心定义语义核对

| 论文符号 | Lean 定义 | 文件与行号 | 语义一致性 |
| --- | --- | --- | --- |
| $q = \chi(F)-1$ | `qOf F := (F.chromaticNumber).toNat - 1` | [StatementDefs.lean](MathPaper/UniformTuran/StatementDefs.lean#L18) | 一致（有限有边图 $\chi(F) \ge 2$） |
| $S_F^{(k)}$ | `suspension F k` on `β ⊕ Fin (k - 2)` | [Basic.lean](MathPaper/UniformTuran/Basic.lean#L77) | 一致 |
| $\pi_{\mathrm u}^{(k-2)}(G)$ | `uniformTuránDensity k G` | [Basic.lean](MathPaper/UniformTuran/Basic.lean#L35-L63) | 一致（`IsDense` 对全体 `J` 量化但 `kCoreEdges k J` 只读取 `(k-2)`-子集，数学等价） |
| $P_j(y)$ | `Pj j y`（用 `Nat.stirlingSecond j i`） | [Polynomials.lean](MathPaper/UniformTuran/Polynomials.lean#L24) | 一致 |
| $b_k(h), B_k(q)$ | `bk k h`; `Bk k q` | [Polynomials.lean](MathPaper/UniformTuran/Polynomials.lean#L29-L32) | 一致（所有定理仅在 `h > 0` 处使用） |
| $W(x), G(x)$ | `Wk k q x`, `Gk k q x` | [Polynomials.lean](MathPaper/UniformTuran/Polynomials.lean#L35-L44) | 一致 |
| $Q_k$ | `Qk k` | [Polynomials.lean](MathPaper/UniformTuran/Polynomials.lean#L48-L60) | 与 `eq:constants`、`eq:general-threshold` 一致 |
| `explicitThreshold` | `4 => 1300, 5 => 8400, 6 => 150000, _ => 0` | [StatementDefs.lean](MathPaper/UniformTuran/StatementDefs.lean#L31) | 一致 |
| $x_*$ 极大值条件 | `IsOddMaximizer k q x` | [StatementDefs.lean](MathPaper/UniformTuran/StatementDefs.lean#L27) | 一致 |
| 驻点方程 `(1.4)` | `stationaryEquation k q x` | [StatementDefs.lean](MathPaper/UniformTuran/StatementDefs.lean#L23) | 一致 |
| 全允许词事件 | `GoodWord R c` | [Weights.lean](MathPaper/UniformTuran/Weights.lean#L24) | 一致 |
| 恒等规范关系 | `R_id m q` | [MarginalCorrection.lean](MathPaper/UniformTuran/MarginalCorrection.lean#L28) | 一致 |
| 规范密度与坏事件概率 | `rowGaugeDensity P μ` / `rowGaugeBadProb P μ H` | [Section7LocalExact.lean](MathPaper/UniformTuran/Section7LocalExact.lean#L4141), [L4264](MathPaper/UniformTuran/Section7LocalExact.lean#L4264) | 一致 |
| 标准模板链 | `StandardTemplateChain p P` | [Section7LocalExact.lean](MathPaper/UniformTuran/Section7LocalExact.lean#L10789) | 一致 |
| 满 $q$ 重 DP 覆盖与对偶色函数 | `FullDPCover`, `IsDPColoring`, `dpColoringCount`, `dualDPColorFunction` | [DualDP.lean](MathPaper/UniformTuran/DualDP.lean#L27-L48) | 一致 |

---

## 5. 构建验证、静态扫描与 36 条定理公理清单

### 5.1 构建与新鲜度
- 根文件检查：`$env:LEAN_NUM_THREADS=1; lake env lean 'MathPaper.lean'` → **exit 0**。
- 传递 `.olean` 新鲜度：`TOTAL_IMPORTED = 170`，**`TOTAL_STALE = 0`**。
- **全新解压冷编译端到端复现（2026-12-29）**：
  - 将发布 ZIP 解压至全新空目录（无 `.lake/`、无项目 `.olean`），工具链解析为 `Lean 4.37.1` / `Lake 5.0.0`。
  - 注：当前测试环境执行 `lake exe cache get` 时两次均因网络端重置无法访问 GitHub（`fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Recv failure: Connection was reset`，exit 1），因此未绕过或伪造下载；改为仅挂载与 `lake-manifest.json` 完全一致的已缓存 `.lake/packages`（零项目 `.olean` 缓存）完成后续冷编译。
  - 运行 `python scripts/build_all.py -j 3 --check-axioms`：
    - `BUILD_OK: 170 modules (170 built, 0 skipped) in 885.0s`
    - `ROOT_CHECK_OK (5.4s)`
    - `AXIOM_CHECK_OK: 36/36 theorems verified (24 standard-only, 12 using allowed literature axioms, 5.3s)`
    - 总耗时 `900.7s`，exit `0`。
  - 在解压目录再次执行 `$env:LEAN_NUM_THREADS=1; lake env lean 'MathPaper.lean'` → exit `0`（`9.6s`）。
- 构建说明：Lean `v4.37.1` 下直接运行 `lake build MathPaper` 会触发 Lake 的 `.trace` 文件指数膨胀问题；工程验证与全量构建应使用随包提供的 [build_all.py](scripts/build_all.py)（详见 [README.md](README.md)）。

### 5.2 静态扫描（去注释后，覆盖全部 170 个导入模块）
- `AXIOM_COUNT = 2`：
  1. [LayerDefects.lean](MathPaper/UniformTuran/LayerDefects.lean#L41)：`axiom directed_turan_unweighted`（Lamaison–Wu Lemma 6，无权有向 Turán 定理）
  2. [PaletteTheorem.lean](MathPaper/UniformTuran/PaletteTheorem.lean#L28)：`axiom thm_palette`（[LSWZ, Thm 1.4]，超图一致性 Turán 密度转 palette 归约定理）
- `CODE_HIT_native_decide = 0`
- `CODE_HIT_sorry = 0`
- `CODE_HIT_admit = 0`
- `CODE_HIT_unsafe = 0`
- `CODE_HIT_implemented_by = 0`
- `CODE_HIT_extern = 0`

> 注：[AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean) 对全部 `2^15 = 32768` 个 `K_6` 子图使用 16 组 × 2048 掩码的纯内核 `decide` 完成 14 路打包计数（零 `native_decide`），总打包值经验证为 `34498756414184463551994573669936259777641999193818988545`。

### 5.3 全部 36 条核心定理 `#print axioms` 核验表（经由 `import MathPaper`，exit 0）

所有 36 条定理均无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`：

| 定理 | 依赖公理 |
| --- | --- |
| `UniformTuran.thm_main` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted, thm_palette]` |
| `UniformTuran.thm_general` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted, thm_palette]` |
| `UniformTuran.thm_general_small` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted, thm_palette]` |
| `UniformTuran.thm_DP` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.cor_loss` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted, thm_palette]` |
| `UniformTuran.cor_degree` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted, thm_palette]` |
| `UniformTuran.cor_unimarg` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.standardTemplateLocalComparisonTarget_holds` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.lem_forest_k4_sharp` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.I2_le_sharp` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.K_ge_k4` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.P_ge_k4` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.prop_penalty` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted]` |
| `UniformTuran.prop_coupling` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.prop_coupling_Z` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.lem_k5_closure` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.lem_k5_forests` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.prop_k5_penalty` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted]` |
| `UniformTuran.lem_six_counts` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.lem_k6_estimates` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.k6_penalty_exact` | `[propext, Classical.choice, Quot.sound, directed_turan_unweighted]` |
| `UniformTuran.rem_small_q1` | `[propext, Classical.choice, Quot.sound, thm_palette]` |
| `UniformTuran.rem_small_k3_pullback` | `[propext, Classical.choice, Quot.sound, thm_palette]` |
| `UniformTuran.rem_small_k3_lower` | `[propext, Classical.choice, Quot.sound, thm_palette]` |
| `UniformTuran.rem_sec5_cloning_counterexample` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.sec9_1_Gk_one_formulas` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.sec9_1_k4_Psi` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.sec9_1_k5_quartic` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.sec11_q3_lower_bound` | `[propext, Classical.choice, Quot.sound, thm_palette]` |
| `UniformTuran.sec11_q3_k4_comparison` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB1_perm_count` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB1_even_max` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB1_odd_max` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB2_cyclic_shift` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB2_ordinary_shift` | `[propext, Classical.choice, Quot.sound]` |
| `UniformTuran.appendixB3_k5_q4_check` | `[propext, Classical.choice, Quot.sound]` |

---

## 6. 证明链连通性核查

确认不存在“空壳包装”或“无关定理替换”：

- **`thm_general_holds`**（[TheoremGeneral.lean](MathPaper/UniformTuran/TheoremGeneral.lean#L536)）：`thm_palette` → `auxLoopless_of_admissible` / `auxTFree_of_admissible` → `weights_bound_exists` → `layerA0_nonneg` / `layerA0_le_two_mul_layerT` → `general_penalty_half_complete`（内部经由 `closure_master`、`functional_expansion_of_sum_identities`、`variance_bound`）；偶数下界来自 `even_lower_bound_chromatic`。
- **`thm_general_small_holds`**（[TheoremGeneralSmall.lean](MathPaper/UniformTuran/TheoremGeneralSmall.lean#L17)）：分别调用 `admissible_palette_density_le_Bk_4`、`admissible_palette_density_le_Bk_5`、`admissible_palette_density_le_Bk_6`，并辅以独立导出的精确附录定理 `prop_penalty`、`lem_k5_forests`、`prop_k5_penalty`、`lem_six_counts`、`lem_k6_estimates`、`k6_penalty_exact`。
- **`thm_main_holds`**（[TheoremMain.lean](MathPaper/UniformTuran/TheoremMain.lean#L810)）：偶数分支直接调用 `thm_general_holds`；奇数分支完整串联 `odd_weight_opt_exists`、`odd_lower_bound_of_odd`（调用已证定理 `thm_palette_weighted`）、`thm_palette` 与 `odd_palette_density_le_Gk_of_aux`（第 3–9 节及第 8 节 `standardTemplateLocalComparisonTarget_holds`）。
- **`thm_DP`**（[DualDP.lean](MathPaper/UniformTuran/DualDP.lean#L3032)）：使用 `closure_dpCover`、`lem_k5_closure`（精确系数）、`pGraph_triangle_coverRel` 与 `omegaComponent_fourCycle_coverRel`。
- **`cor_loss`**（[AsymptoticLoss.lean](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794)）、**`cor_degree`**（[AlgebraicDegree.lean](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473)）、**`cor_unimarg`**（[UniformMarginals.lean](MathPaper/UniformTuran/UniformMarginals.lean#L308)）：均直接调用对应主定理及代数/组合模块，且已无任何 `native_decide` 信任依赖。

---

## 7. 细微定义差异与外部边界

- **无害定义差异**：
  1. `IsDense`（[Basic.lean](MathPaper/UniformTuran/Basic.lean#L42)）对所有 `J : Hypergraph α` 量化而非仅 $(k-2)$-均匀图，因 `kCoreEdges k J` 只读取 `(k-2)`-子集，数学等价。
  2. `bk k 0 = 0`（[Polynomials.lean](MathPaper/UniformTuran/Polynomials.lean#L29)），所有引用均在 $h > 0$ 下成立，无影响。
  3. `cor_unimarg` 以 `m = k - 1 ≥ 3` 为参数，与 $k \ge 4$ 等价。
  4. `cor_loss` 第 2、3 分量对 `xstar ∈ [1/2, 3/2]` 且满足 `stationaryEquation` 全称量化；结合 `thm_main` 的存在唯一性与论文等价。
- **显式外部边界**：仅保留 2 条外部文献公理 `thm_palette` 与 `directed_turan_unweighted`，以及第 11 节非命题化的开放问题讨论。工程中未导入的旧草稿 `ForestTaylorBase.lean` 已从发布源码包中排除。

---

## 8. 审计演进摘要

| 指标 | 初审基线 | 高性价比精修后 | 全篇无死角最终版 |
| --- | :---: | :---: | :---: |
| 导入模块数（含根 `MathPaper.lean`） | 163 | 163 | **170**（113,084 LOC） |
| 项目自定义 `axiom` 数 | 3 | **2** | **2** |
| 源码中 `native_decide` 调用点 | 10（34 条公理） | **0（0 条）** | **0（0 条）** |
| `sorry` / `admit` / `unsafe` / `@[implemented_by]` / `@[extern]` | 0 | **0** | **0** |
| 过期 `.olean` 数 | 4 | **0** | **0** |
| 精确覆盖的附录 A/B 与备注定理 | 部分 | 导出 `prop_penalty`、`lem_k5_closure` | **全部补齐（新增 5 模块 / 20 条核心定理）** |

---

## 9. 最终结论

- **A. 已严格对应且通过全量核验**：全部主定理、推论、第 8 节局部比较、附录 A.1/A.2/A.3 全部精确计数与惩罚定理、Remark `rem:small`、第 5 节克隆反例、第 9.1 节显式公式、第 11 节 `q = 3` 下界及对比、附录 B.1/B.2/B.3 全部有限计数与验证（共 36 条核心核验定理，其中 24 条仅依赖 Lean 标准公理）。
- **B. 编译通过但不能确认与论文一致**：**无**。
- **C. 仍未在工程内自证的边界**：仅剩 2 条来自外部既有文献的公理假设（`thm_palette`、`directed_turan_unweighted`），以及第 11 节本质上非命题化的开放问题讨论。
- **D. 总体结论**：在显式披露上述 2 条外部文献公理的前提下，整篇论文的全部带编号结果、附录精确计数/惩罚、小参数备注、反例与有限验证均已完成零 `native_decide`、零 `sorry`、零过期 `.olean` 的一致 Lean 4 形式化，可直接用于公开归档。
