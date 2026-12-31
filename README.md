# Uniform Turán Densities of Graph Suspensions — Lean 4 Formalization

> **Language**: **English** | [简体中文](README.zh-CN.md)

This repository contains the Lean 4 formalization of the paper ***Uniform Turán densities of graph suspensions***. All numbered main theorems, corollaries, the Section 8 local comparison lemma, the exact Appendix A.1/A.2/A.3 counts and penalty theorems (`k = 4, 5, 6`), small-parameter remarks, the Section 5 cloning counterexample, the Section 9.1 explicit formulas, the Section 11 `q = 3` comparison, and the finite enumerations in Appendix B have been formalized and verified.

## Project Scale and Toolchain

- **Lean toolchain**: `leanprover/lean4:v4.37.1` (pinned in `lean-toolchain`)
- **Mathlib version**: `v4.37.1` (pinned in `lakefile.toml` and `lake-manifest.json`)
- **Codebase size**: `MathPaper.lean` plus **169** transitively imported modules (**170 `.lean` files**, **113,084 lines** of Lean code)
- **Trust base**: **0** occurrences of `sorry`, `admit`, `native_decide`, `unsafe`, `@[implemented_by]`, or `@[extern]`; exactly **2** explicitly documented external literature axioms (detailed below)

---

## Trust Base and Axiom Audit

A comment-stripped static scan across all 170 imported modules, together with `#check` and `#print axioms` executed via `import MathPaper` on all 36 core theorems (exit code `0`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`), confirms the following trust base:

| Axiom Category | Location | Description |
| --- | --- | --- |
| Standard axioms | Lean / Mathlib core | `propext`, `Classical.choice`, `Quot.sound` (**24 / 36** core theorems depend only on these three) |
| Literature axiom 1 | [PaletteTheorem.lean:28](MathPaper/UniformTuran/PaletteTheorem.lean#L28) | `UniformTuran.thm_palette`: reduction from uniform Turán density to palette density ([LSWZ, Thm 1.4]) |
| Literature axiom 2 | [LayerDefects.lean:41](MathPaper/UniformTuran/LayerDefects.lean#L41) | `UniformTuran.directed_turan_unweighted`: unweighted directed Turán density inequality ([LW, Lemma 6]) |

> **Note**: The weighted variants (`thm_palette_weighted` and `directed_turan_weighted`) are **proved as theorems** in Lean from the two unweighted literature axioms above via cloning and rational approximation. All 10 historical uses of `native_decide` have been replaced by pure-kernel `decide` or direct proofs. See [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md) for the complete audit and per-theorem axiom report.

---

## Paper-to-Lean Theorem Map (36 Core Theorems)

> All Lean theorems below live in the `UniformTuran` namespace.

### 1. Main Theorems, Corollaries, and Section 8 Local Comparison

| Paper Result | Lean Theorem | Source Location | External Axioms |
| --- | --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `thm_main` | [Statements.lean:25](MathPaper/UniformTuran/Statements.lean#L25) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`thm:general`) | `thm_general` | [Statements.lean:42](MathPaper/UniformTuran/Statements.lean#L42) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`k = 4, 5, 6`) | `thm_general_small` | [Statements.lean:50](MathPaper/UniformTuran/Statements.lean#L50) | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.4 (`thm:DP`) | `thm_DP` | [DualDP.lean:3032](MathPaper/UniformTuran/DualDP.lean#L3032) | Standard only |
| Corollary (`cor:loss`) | `cor_loss` | [AsymptoticLoss.lean:1794](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794) | `directed_turan_unweighted`, `thm_palette` |
| Corollary (`cor:degree`) | `cor_degree` | [AlgebraicDegree.lean:1473](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473) | `directed_turan_unweighted`, `thm_palette` |
| Corollary (`cor:unimarg`) | `cor_unimarg` | [UniformMarginals.lean:308](MathPaper/UniformTuran/UniformMarginals.lean#L308) | Standard only |
| Section 8 (`lem:local`) | `standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean:409](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | Standard only |

### 2. Appendix A (Exact Results for `k = 4, 5, 6`)

| Paper Result | Lean Theorem | Source Location | External Axioms |
| --- | --- | --- | --- |
| Lemma A.1 (`lem:forest`) | `lem_forest_k4_sharp` | [AppendixACoupling.lean:262](MathPaper/UniformTuran/AppendixACoupling.lean#L262) | Standard only |
| Lemma A.2 (`lem:moments`, `I₂`) | `I2_le_sharp` | [SmallShared.lean:894](MathPaper/UniformTuran/SmallShared.lean#L894) | Standard only |
| Lemma A.2 (`lem:moments`, `K`) | `K_ge_k4` | [SmallK4.lean:654](MathPaper/UniformTuran/SmallK4.lean#L654) | Standard only |
| Lemma A.2 (`lem:moments`, `P`) | `P_ge_k4` | [SmallK4.lean:1066](MathPaper/UniformTuran/SmallK4.lean#L1066) | Standard only |
| Proposition A.3 (`prop:penalty`) | `prop_penalty` | [AppendixACoupling.lean:333](MathPaper/UniformTuran/AppendixACoupling.lean#L333) | `directed_turan_unweighted` |
| Proposition A.4 (`prop:coupling`) | `prop_coupling` | [AppendixACoupling.lean:1568](MathPaper/UniformTuran/AppendixACoupling.lean#L1568) | Standard only |
| Proposition A.4 (`Z` expectation) | `prop_coupling_Z` | [AppendixACoupling.lean:1645](MathPaper/UniformTuran/AppendixACoupling.lean#L1645) | Standard only |
| Appendix A.2 (`lem:k5-closure`) | `lem_k5_closure` | [DualDP.lean:2961](MathPaper/UniformTuran/DualDP.lean#L2961) | Standard only |
| Appendix A.2 (`lem:k5-forests`) | `lem_k5_forests` | [AppendixAK5Exact.lean:1336](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1336) | Standard only |
| Appendix A.2 (`prop:k5-penalty`) | `prop_k5_penalty` | [AppendixAK5Exact.lean:1571](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1571) | `directed_turan_unweighted` |
| Appendix A.3 (`lem:six-counts`) | `lem_six_counts` | [AppendixAK6Exact.lean:1365](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1365) | Standard only |
| Appendix A.3 (`lem:k6-estimates`) | `lem_k6_estimates` | [AppendixAK6Exact.lean:1493](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1493) | Standard only |
| Appendix A.3 (exact penalty) | `k6_penalty_exact` | [AppendixAK6Exact.lean:1663](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1663) | `directed_turan_unweighted` |

### 3. Remarks, Counterexample, Section 9.1 Formulas, Section 11, and Appendix B

| Paper Result | Lean Theorem | Source Location | External Axioms |
| --- | --- | --- | --- |
| Remark `rem:small` (`q = 1`) | `rem_small_q1` | [RemarksAndSmall.lean:71](MathPaper/UniformTuran/RemarksAndSmall.lean#L71) | `thm_palette` |
| Remark `rem:small` (`k = 3` pullback) | `rem_small_k3_pullback` | [RemarksAndSmall.lean:137](MathPaper/UniformTuran/RemarksAndSmall.lean#L137) | `thm_palette` |
| Remark `rem:small` (`k = 3` lower bound) | `rem_small_k3_lower` | [RemarksAndSmall.lean:385](MathPaper/UniformTuran/RemarksAndSmall.lean#L385) | `thm_palette` |
| Section 5 cloning counterexample | `rem_sec5_cloning_counterexample` | [RemarksAndSmall.lean:598](MathPaper/UniformTuran/RemarksAndSmall.lean#L598) | Standard only |
| Section 9.1 (`G_k(q, 1)` formulas) | `sec9_1_Gk_one_formulas` | [RemarksAndSmall.lean:788](MathPaper/UniformTuran/RemarksAndSmall.lean#L788) | Standard only |
| Section 9.1 (`k = 4` `Ψ` properties) | `sec9_1_k4_Psi` | [RemarksAndSmall.lean:842](MathPaper/UniformTuran/RemarksAndSmall.lean#L842) | Standard only |
| Section 9.1 (`k = 5` quartic equation) | `sec9_1_k5_quartic` | [RemarksAndSmall.lean:955](MathPaper/UniformTuran/RemarksAndSmall.lean#L955) | Standard only |
| Section 11 (`q = 3` lower bound) | `sec11_q3_lower_bound` | [Section11Remarks.lean:304](MathPaper/UniformTuran/Section11Remarks.lean#L304) | `thm_palette` |
| Section 11 (`q = 3, k = 4` comparison) | `sec11_q3_k4_comparison` | [Section11Remarks.lean:334](MathPaper/UniformTuran/Section11Remarks.lean#L334) | Standard only |
| Appendix B.1 permutation count | `appendixB1_perm_count` | [AppendixBCounts.lean:496](MathPaper/UniformTuran/AppendixBCounts.lean#L496) | Standard only |
| Appendix B.1 even maximum | `appendixB1_even_max` | [AppendixBCounts.lean:607](MathPaper/UniformTuran/AppendixBCounts.lean#L607) | Standard only |
| Appendix B.1 odd maximum | `appendixB1_odd_max` | [AppendixBCounts.lean:656](MathPaper/UniformTuran/AppendixBCounts.lean#L656) | Standard only |
| Appendix B.2 cyclic shift count | `appendixB2_cyclic_shift` | [AppendixBCounts.lean:841](MathPaper/UniformTuran/AppendixBCounts.lean#L841) | Standard only |
| Appendix B.2 ordinary shift count | `appendixB2_ordinary_shift` | [AppendixBCounts.lean:1135](MathPaper/UniformTuran/AppendixBCounts.lean#L1135) | Standard only |
| Appendix B.3 (`k = 5, q = 4` check) | `appendixB3_k5_q4_check` | [AppendixBCounts.lean:1870](MathPaper/UniformTuran/AppendixBCounts.lean#L1870) | Standard only |

> **Note**: [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean) verifies all `2^15 = 32,768` subgraphs of `K_6` via pure-kernel `decide` over 16 packed chunks of 2,048 masks each (14-lane packing, zero `native_decide`, ~95 s single-threaded compile time).

---

## Repository Layout

```text
MathPaper/
├── lean-toolchain               # Pinned leanprover/lean4:v4.37.1
├── lakefile.toml                # Lake manifest config (Mathlib v4.37.1)
├── lake-manifest.json           # Exact dependency commit locks
├── .gitignore
├── LICENSE                      # MIT License
├── MathPaper.lean               # Root entry point (imports all 169 modules)
├── README.md                    # English README (this file)
├── README.zh-CN.md              # Chinese README
├── FORMALIZATION_AUDIT.md       # Independent consistency audit report (English)
├── FORMALIZATION_AUDIT.zh-CN.md # Independent consistency audit report (Chinese)
├── 进度报告.md                   # Historical development log (Chinese)
├── 入门指南.md                   # Lean 4 quick-start guide (Chinese)
├── scripts/
│   └── build_all.py             # Topological DAG builder & 36-theorem axiom checker
└── MathPaper/
    ├── Basic.lean               # Basic smoke check
    ├── Tutorial.lean            # Introductory tactic examples
    └── UniformTuran/            # 167 formalization modules for the paper
```

---

## Reproduction and Verification

### 1. Fetch Mathlib Precompiled Cache

From the repository root, run:

```bash
lake exe cache get
```

### 2. Full Topological Build and Root Check (Recommended)

> **Important (Lean `v4.37.1` Lake bug)**: Do **not** run `lake build MathPaper` directly. In Lean `v4.37.1`, Lake triggers exponential `.trace` file duplication on this dependency graph. After running `lake exe cache get`, use the zero-dependency Python build script `scripts/build_all.py`, which invokes `lean` directly in topological DAG order with `LEAN_NUM_THREADS=1` per process.

```bash
# Single-threaded full cold build (170 modules) + root check
python scripts/build_all.py

# Parallel build with 2–3 workers (recommended on 16 GB+ RAM)
python scripts/build_all.py -j 2

# Build + root check + #print axioms verification on all 36 core theorems
python scripts/build_all.py --check-axioms
```

Once all `.olean` files are built, you can also check the root file standalone:

PowerShell:
```powershell
$env:LEAN_NUM_THREADS = 1
lake env lean 'MathPaper.lean'
```

Bash / zsh:
```bash
LEAN_NUM_THREADS=1 lake env lean MathPaper.lean
```

### 3. Manual Per-Module Compilation (Optional)

```powershell
$env:LEAN_NUM_THREADS = 1
lake env lean -R . -D 'pp.unicode.fun=true' -D 'relaxedAutoImplicit=false' -D 'maxSynthPendingDepth=3' `
  -o '.lake\build\lib\lean\<RelPath>.olean' '<RelPath>.lean'
```

Compile modules in import order (e.g., substitute `MathPaper\UniformTuran\AppendixAK6Exact` or `MathPaper` for `<RelPath>`).

### 4. Manual Axiom Check (Optional)

After building `.olean` files:

```bash
LEAN_NUM_THREADS=1 lake env lean --stdin <<'EOF'
import MathPaper
#check @UniformTuran.thm_main
#print axioms UniformTuran.thm_main
#print axioms UniformTuran.thm_DP
#print axioms UniformTuran.lem_six_counts
EOF
```

Expected output contains no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

---

## License

Released under the [MIT License](LICENSE).

## Scope Notes and Documentation

- The only remaining external assumptions are the two literature axioms `thm_palette` and `directed_turan_unweighted`. The open problems discussed in Section 11 of the paper are not formal theorem statements.
- Full theorem-by-theorem verification, `#check` signatures, proof-chain checks, and `#print axioms` listings for all 36 core theorems are available in [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md) (Chinese version: [FORMALIZATION_AUDIT.zh-CN.md](FORMALIZATION_AUDIT.zh-CN.md)).
- Chronological development notes are recorded in [进度报告.md](进度报告.md).
