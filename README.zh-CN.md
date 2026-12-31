# Uniform Turán Densities of Graph Suspensions — Lean 4 形式化工程

> **Language**: [English](README.md) | **简体中文**

本仓库是论文 **《Uniform Turán densities of graph suspensions》** 的完整 Lean 4 形式化工程。全部带编号主定理、推论、第 8 节局部比较、附录 A.1/A.2/A.3 精确计数与惩罚定理、小参数备注、反例、第 9.1 节显式公式、第 11 节 `q = 3` 下界对比以及附录 B 全部有限计数验证均已形式化并通过全量核验。

## 工程规模与环境

- **Lean 工具链**：`leanprover/lean4:v4.37.1`（见 `lean-toolchain`）
- **Mathlib 版本**：`v4.37.1`（见 `lakefile.toml` 与 `lake-manifest.json`）
- **源码规模**：根文件 `MathPaper.lean` 及传递导入的 **169** 个模块（共 **170 个 `.lean` 文件**、**113,084 行** Lean 代码）
- **信任基**：**0** 个 `sorry` / `admit` / `native_decide` / `unsafe` / `@[implemented_by]` / `@[extern]`；仅保留 **2 条**显式外部文献公理（见下节）

---

## 信任基与公理审计

去注释后对全部 170 个导入模块执行静态扫描，并通过 `import MathPaper` 对全部 36 条核心定理执行 `#check` 与 `#print axioms`（exit 0，无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`）：

| 公理 | 声明位置 | 说明 |
|---|---|---|
| 标准公理 | Lean/Mathlib 内置 | `propext`、`Classical.choice`、`Quot.sound`（**24/36** 条核心定理仅依赖此三者） |
| 文献公理 1 | [PaletteTheorem.lean:28](MathPaper/UniformTuran/PaletteTheorem.lean#L28) | `UniformTuran.thm_palette`：超图一致性 Turán 密度到 palette 密度的归约定理 |
| 文献公理 2 | [LayerDefects.lean:41](MathPaper/UniformTuran/LayerDefects.lean#L41) | `UniformTuran.directed_turan_unweighted`：有向图 Turán 密度定理 |

> 注：原有的 `thm_palette_weighted` 与 `directed_turan_weighted` 两条冗余公理已分别由上述两条公理在工程内严格证出；全部 10 处历史 `native_decide` 已全部替换为纯内核 `decide` 或严格证明项。完整核验记录见 [FORMALIZATION_AUDIT.zh-CN.md](FORMALIZATION_AUDIT.zh-CN.md)（英文版见 [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md)）。

---

## 论文结果 ↔ Lean 定理总表（36 条核心定理）

> 以下定理均位于 `UniformTuran` 命名空间。

### 1. 主定理、推论与第 8 节局部比较

| 论文结果 | Lean 定理 | 文件与行号 | 外部公理 |
|---|---|---|---|
| Theorem 1.1 (`thm:main`) | `thm_main` | [Statements.lean:25](MathPaper/UniformTuran/Statements.lean#L25) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`thm:general`) | `thm_general` | [Statements.lean:42](MathPaper/UniformTuran/Statements.lean#L42) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3（`k=4,5,6`） | `thm_general_small` | [Statements.lean:50](MathPaper/UniformTuran/Statements.lean#L50) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.4 (`thm:DP`) | `thm_DP` | [DualDP.lean:3032](MathPaper/UniformTuran/DualDP.lean#L3032) | 仅标准公理 |
| Corollary (`cor:loss`) | `cor_loss` | [AsymptoticLoss.lean:1794](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794) | `directed_turan_unweighted`, `thm_palette` |
| Corollary (`cor:degree`) | `cor_degree` | [AlgebraicDegree.lean:1473](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473) | `directed_turan_unweighted`, `thm_palette` |
| Corollary (`cor:unimarg`) | `cor_unimarg` | [UniformMarginals.lean:308](MathPaper/UniformTuran/UniformMarginals.lean#L308) | 仅标准公理 |
| Section 8 (`lem:local`) | `standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean:409](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | 仅标准公理 |

### 2. 附录 A（A.1 `k=4`、A.2 `k=5`、A.3 `k=6`）

| 论文结果 | Lean 定理 | 文件与行号 | 外部公理 |
|---|---|---|---|
| Lemma A.1 (`lem:forest`) | `lem_forest_k4_sharp` | [AppendixACoupling.lean:262](MathPaper/UniformTuran/AppendixACoupling.lean#L262) | 仅标准公理 |
| Lemma A.2 (`lem:moments`, `I₂`) | `I2_le_sharp` | [SmallShared.lean:894](MathPaper/UniformTuran/SmallShared.lean#L894) | 仅标准公理 |
| Lemma A.2 (`lem:moments`, `K`) | `K_ge_k4` | [SmallK4.lean:654](MathPaper/UniformTuran/SmallK4.lean#L654) | 仅标准公理 |
| Lemma A.2 (`lem:moments`, `P`) | `P_ge_k4` | [SmallK4.lean:1066](MathPaper/UniformTuran/SmallK4.lean#L1066) | 仅标准公理 |
| Proposition A.3 (`prop:penalty`) | `prop_penalty` | [AppendixACoupling.lean:333](MathPaper/UniformTuran/AppendixACoupling.lean#L333) | `directed_turan_unweighted` |
| Proposition A.4 (`prop:coupling`) | `prop_coupling` | [AppendixACoupling.lean:1568](MathPaper/UniformTuran/AppendixACoupling.lean#L1568) | 仅标准公理 |
| Proposition A.4（`Z` 期望） | `prop_coupling_Z` | [AppendixACoupling.lean:1645](MathPaper/UniformTuran/AppendixACoupling.lean#L1645) | 仅标准公理 |
| Appendix A.2 (`lem:k5-closure`) | `lem_k5_closure` | [DualDP.lean:2961](MathPaper/UniformTuran/DualDP.lean#L2961) | 仅标准公理 |
| Appendix A.2 (`lem:k5-forests`) | `lem_k5_forests` | [AppendixAK5Exact.lean:1336](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1336) | 仅标准公理 |
| Appendix A.2 (`prop:k5-penalty`) | `prop_k5_penalty` | [AppendixAK5Exact.lean:1571](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1571) | `directed_turan_unweighted` |
| Appendix A.3 (`lem:six-counts`) | `lem_six_counts` | [AppendixAK6Exact.lean:1365](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1365) | 仅标准公理 |
| Appendix A.3 (`lem:k6-estimates`) | `lem_k6_estimates` | [AppendixAK6Exact.lean:1493](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1493) | 仅标准公理 |
| Appendix A.3（精确惩罚） | `k6_penalty_exact` | [AppendixAK6Exact.lean:1663](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1663) | `directed_turan_unweighted` |

### 3. 备注、反例、第 9.1 节显式公式、第 11 节与附录 B

| 论文结果 | Lean 定理 | 文件与行号 | 外部公理 |
|---|---|---|---|
| Remark `rem:small`（`q=1`） | `rem_small_q1` | [RemarksAndSmall.lean:71](MathPaper/UniformTuran/RemarksAndSmall.lean#L71) | `thm_palette` |
| Remark `rem:small`（`k=3` 回拉） | `rem_small_k3_pullback` | [RemarksAndSmall.lean:137](MathPaper/UniformTuran/RemarksAndSmall.lean#L137) | `thm_palette` |
| Remark `rem:small`（`k=3` 下界） | `rem_small_k3_lower` | [RemarksAndSmall.lean:385](MathPaper/UniformTuran/RemarksAndSmall.lean#L385) | `thm_palette` |
| Section 5 克隆反例 | `rem_sec5_cloning_counterexample` | [RemarksAndSmall.lean:598](MathPaper/UniformTuran/RemarksAndSmall.lean#L598) | 仅标准公理 |
| Section 9.1（`G_k(q,1)` 式） | `sec9_1_Gk_one_formulas` | [RemarksAndSmall.lean:788](MathPaper/UniformTuran/RemarksAndSmall.lean#L788) | 仅标准公理 |
| Section 9.1（`k=4` `Ψ` 性质） | `sec9_1_k4_Psi` | [RemarksAndSmall.lean:842](MathPaper/UniformTuran/RemarksAndSmall.lean#L842) | 仅标准公理 |
| Section 9.1（`k=5` 四次方程） | `sec9_1_k5_quartic` | [RemarksAndSmall.lean:955](MathPaper/UniformTuran/RemarksAndSmall.lean#L955) | 仅标准公理 |
| Section 11（`q=3` 下界） | `sec11_q3_lower_bound` | [Section11Remarks.lean:304](MathPaper/UniformTuran/Section11Remarks.lean#L304) | `thm_palette` |
| Section 11（`q=3, k=4` 对比） | `sec11_q3_k4_comparison` | [Section11Remarks.lean:334](MathPaper/UniformTuran/Section11Remarks.lean#L334) | 仅标准公理 |
| Appendix B.1 置换计数 | `appendixB1_perm_count` | [AppendixBCounts.lean:496](MathPaper/UniformTuran/AppendixBCounts.lean#L496) | 仅标准公理 |
| Appendix B.1 偶数极大 | `appendixB1_even_max` | [AppendixBCounts.lean:607](MathPaper/UniformTuran/AppendixBCounts.lean#L607) | 仅标准公理 |
| Appendix B.1 奇数极大 | `appendixB1_odd_max` | [AppendixBCounts.lean:656](MathPaper/UniformTuran/AppendixBCounts.lean#L656) | 仅标准公理 |
| Appendix B.2 循环移位计数 | `appendixB2_cyclic_shift` | [AppendixBCounts.lean:841](MathPaper/UniformTuran/AppendixBCounts.lean#L841) | 仅标准公理 |
| Appendix B.2 普通移位计数 | `appendixB2_ordinary_shift` | [AppendixBCounts.lean:1135](MathPaper/UniformTuran/AppendixBCounts.lean#L1135) | 仅标准公理 |
| Appendix B.3（`k=5, q=4` 验证） | `appendixB3_k5_q4_check` | [AppendixBCounts.lean:1870](MathPaper/UniformTuran/AppendixBCounts.lean#L1870) | 仅标准公理 |

> 注：`MathPaper/UniformTuran/AppendixAK6Exact.lean` 对全部 `2^15 = 32768` 个 `K_6` 子图使用 16 组 × 2048 掩码的纯内核 `decide` 完成 14 路打包计数（零 `native_decide`），编译时间约 1 分 20 秒。

---

## 目录结构

```text
MathPaper/
├── lean-toolchain               # 锁定 leanprover/lean4:v4.37.1
├── lakefile.toml                # Lake 配置与 Mathlib v4.37.1 依赖
├── lake-manifest.json           # 精确锁定依赖提交
├── .gitignore
├── LICENSE                      # MIT 开源许可协议
├── MathPaper.lean               # 根入口文件（导入全部 169 个模块）
├── README.md                    # 英文主说明（English README）
├── README.zh-CN.md              # 中文说明（本文件）
├── 进度报告.md                   # 开发与核验里程碑日志
├── FORMALIZATION_AUDIT.md       # 独立一致性审计报告（英文主版）
├── FORMALIZATION_AUDIT.zh-CN.md # 独立一致性审计报告（中文版）
├── 入门指南.md                   # Lean 4 环境入门说明
├── scripts/
│   └── build_all.py             # 全工程拓扑构建与 36 条定理公理校验脚本
└── MathPaper/
    ├── Basic.lean               # 基础环境检查样例
    ├── Tutorial.lean            # 入门示例
    └── UniformTuran/            # 167 个论文形式化模块
```

---

## 复现与验证指引

### 1. 获取 Mathlib 缓存

解压源码后，在项目根目录运行：

```powershell
lake exe cache get
```

### 2. 全量构建与根文件检查（推荐）

> **重要提示（Lean v4.37.1 Lake 已知问题）**：请**不要**直接运行 `lake build MathPaper`，该版本 Lake 在本工程大型依赖图上会触发 `.trace` 文件指数膨胀问题。首次解压且完成 `lake exe cache get` 后，请使用随包提供的零依赖拓扑构建脚本 `scripts/build_all.py`（每个子进程锁定 `LEAN_NUM_THREADS=1`）：

```powershell
# 单线程全量构建全部 170 个模块并执行根文件检查
python scripts/build_all.py

# 若内存 ≥ 16 GB，也可启用 2 路并发加速
python scripts/build_all.py -j 2

# 构建同时执行 36 条核心定理的 #print axioms 校验
python scripts/build_all.py --check-axioms
```

全部 `.olean` 就绪后，也可随时单独执行根文件检查：

```powershell
$env:LEAN_NUM_THREADS = 1
lake env lean 'MathPaper.lean'
```

### 3. 手动逐模块编译为 `.olean`（可选）

```powershell
$env:LEAN_NUM_THREADS = 1
lake env lean -R . -D 'pp.unicode.fun=true' -D 'relaxedAutoImplicit=false' -D 'maxSynthPendingDepth=3' `
  -o '.lake\build\lib\lean\<RelPath>.olean' '<RelPath>.lean'
```

例如检查 `AppendixAK6Exact.lean` 或 `MathPaper.lean` 时将 `<RelPath>` 替换为 `MathPaper\UniformTuran\AppendixAK6Exact` 或 `MathPaper`（需按导入拓扑顺序构建）。

### 4. 手动公理依赖复核（可选）

在全部 `.olean` 就绪后，运行：

```powershell
$env:LEAN_NUM_THREADS = 1
@'
import MathPaper
#check @UniformTuran.thm_main
#print axioms UniformTuran.thm_main
#print axioms UniformTuran.thm_DP
#print axioms UniformTuran.lem_six_counts
'@ | lake env lean --stdin
```

预期输出中不会出现 `sorryAx`、`Lean.ofReduceBool` 或 `Lean.trustCompiler`。

---

## 许可协议

本项目采用 [MIT License](LICENSE) 开源发布。

## 已知边界与相关文档

- 仍保留的 2 条外部文献公理为 `thm_palette` 与 `directed_turan_unweighted`；论文第 11 节中的开放问题讨论本质上不属于形式命题。
- 详细逐条核对、证明链追踪与 36 条定理完整 `#print axioms` 输出请参阅 [FORMALIZATION_AUDIT.zh-CN.md](FORMALIZATION_AUDIT.zh-CN.md)（英文版见 [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md)）。
- 历史开发记录请参阅 [进度报告.md](进度报告.md)。
