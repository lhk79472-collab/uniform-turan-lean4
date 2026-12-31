# Lean 4 Formalization Consistency Audit Report: *Uniform Turán densities of graph suspensions*

> **Language**: **English** | [简体中文](FORMALIZATION_AUDIT.zh-CN.md)

> **Note**: This report reflects the final consistent state verified on 2026-12-29 after completing the full formalization and verification suite. All source links use repository-relative paths suitable for GitHub, Zenodo, and arXiv archiving.

## 1. Scope and Methodology

- **Paper**: *Uniform Turán densities of graph suspensions* (`Uniform_Turan_Suspension.tex`, 2,954 lines)
- **Lean project**: root entry [MathPaper.lean](MathPaper.lean), source directory `MathPaper/UniformTuran/`
- **Toolchain & dependencies**: Lean `v4.37.1` (`lean-toolchain`), Mathlib `v4.37.1` (`lakefile.toml`, `lake-manifest.json`)
- **Scale**: **170 `.lean` modules** in the transitive import closure of `MathPaper.lean` (`MathPaper.lean` + 169 files under `MathPaper/`), totaling **113,084 lines** of Lean code
- **Verification methodology**:
  1. Line-by-line comparison of definitions, quantifiers, hypotheses, constants, and conclusions against the paper TeX source;
  2. Root verification via `$env:LEAN_NUM_THREADS=1; lake env lean 'MathPaper.lean'` (and clean cold compilation of all 170 modules via [build_all.py](scripts/build_all.py));
  3. Transitive `.olean` staleness check across all 170 imported modules;
  4. Comment-stripped static scan for `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `@[implemented_by]`, and `@[extern]`;
  5. `#check` and `#print axioms` verification via `import MathPaper` on all **36 core theorems**.

---

## 2. Paper Result ↔ Lean Theorem Map

### 2.1 Main Theorems, Corollaries, and Section 8 Local Comparison

> All Lean theorems in this section reside in the `UniformTuran` namespace.

| Paper Result | Lean Theorem | Location | Status | External Axioms |
| --- | --- | --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `thm_main` → `thm_main_holds` | [Statements.lean:25](MathPaper/UniformTuran/Statements.lean#L25) → [TheoremMain.lean:810](MathPaper/UniformTuran/TheoremMain.lean#L810) | **Verified** | `directed_turan_unweighted`, `thm_palette` |
| Corollary 1.2 (`cor:loss`) | `cor_loss` | [AsymptoticLoss.lean:1794](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794) | **Verified** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`thm:general`, `Q_k`) | `thm_general` → `thm_general_holds` | [Statements.lean:42](MathPaper/UniformTuran/Statements.lean#L42) → [TheoremGeneral.lean:536](MathPaper/UniformTuran/TheoremGeneral.lean#L536) | **Verified** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.3 (`k = 4, 5, 6`) | `thm_general_small` → `thm_general_small_holds` | [Statements.lean:50](MathPaper/UniformTuran/Statements.lean#L50) → [TheoremGeneralSmall.lean:17](MathPaper/UniformTuran/TheoremGeneralSmall.lean#L17) | **Verified** | `directed_turan_unweighted`, `thm_palette` |
| Theorem 1.4 (`thm:DP`) | `thm_DP` | [DualDP.lean:3032](MathPaper/UniformTuran/DualDP.lean#L3032) | **Verified** | Standard only |
| Thm 1.4 follow-ups | `dualDPColorFunction_not_eventually_polynomial`, `odd_density_strictly_gt_dualDP_normalized` | [AsymptoticLoss.lean:1908](MathPaper/UniformTuran/AsymptoticLoss.lean#L1908), [1967](MathPaper/UniformTuran/AsymptoticLoss.lean#L1967) | **Verified** | Standard only; second inherits `thm_main` |
| Corollary `cor:degree` (Sec 9.2) | `cor_degree` | [AlgebraicDegree.lean:1473](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473) | **Verified** | `directed_turan_unweighted`, `thm_palette` |
| Corollary `cor:unimarg` (Sec 10) | `cor_unimarg` | [UniformMarginals.lean:308](MathPaper/UniformTuran/UniformMarginals.lean#L308) | **Verified** | Standard only |
| Lemma 8.1 (`lem:local`) | `standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean:409](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | **Verified** | Standard only |

### 2.2 Core Lemmas and Remarks (Sections 2–9)

| Paper Result | Lean Name | Location | Status | Notes |
| --- | --- | --- | --- | --- |
| Theorem 2.1 (`thm:palette`, [LSWZ]) | `axiom thm_palette` | [PaletteTheorem.lean:28](MathPaper/UniformTuran/PaletteTheorem.lean#L28) | **Literature axiom** | External result [LSWZ, Thm 1.4] |
| Sec 2.2 weighted palette theorem | `theorem thm_palette_weighted` | [Weighted.lean:194](MathPaper/UniformTuran/Weighted.lean#L194) | **Verified (proved)** | Proved from `thm_palette` via cloning and rational approximation |
| Lemma 2.2 (`lem:free`) | `pairClosure_admissible`, `density_le_pairClosurePalette`, `auxLoopless_of_admissible`, `auxTFree_of_admissible` | [PairClosure.lean:14](MathPaper/UniformTuran/PairClosure.lean#L14), [Palette.lean:86](MathPaper/UniformTuran/Palette.lean#L86), [Free.lean:64](MathPaper/UniformTuran/Free.lean#L64), [TFree.lean:144](MathPaper/UniformTuran/TFree.lean#L144) | **Verified** | All four parts covered |
| Lemma 2.3 (`lem:polynomial`) | `bk_eq_bipPolynomial_of_pos`, `eq_asymptotic_Bk` | [ForestPolynomialExtend.lean:69](MathPaper/UniformTuran/ForestPolynomialExtend.lean#L69), [AsymptoticLoss.lean:1691](MathPaper/UniformTuran/AsymptoticLoss.lean#L1691) | **Verified** | Polynomial identity and leading coefficients |
| Remark 2.4 (`rem:fourperm`) | `rem_fourperm` | [AppendixACoupling.lean:1224](MathPaper/UniformTuran/AppendixACoupling.lean#L1224) | **Verified** | Standard axioms only |
| Remark 2.5 (`rem:small`, `q = 1`) | `rem_small_q1` | [RemarksAndSmall.lean:71](MathPaper/UniformTuran/RemarksAndSmall.lean#L71) | **Verified** | Depends only on `thm_palette` |
| Remark 2.5 (`rem:small`, `k = 3` pullback) | `rem_small_k3_pullback` | [RemarksAndSmall.lean:137](MathPaper/UniformTuran/RemarksAndSmall.lean#L137) | **Verified** | Depends only on `thm_palette` |
| Remark 2.5 (`rem:small`, `k = 3` lower bound) | `rem_small_k3_lower` | [RemarksAndSmall.lean:385](MathPaper/UniformTuran/RemarksAndSmall.lean#L385) | **Verified** | Depends only on `thm_palette` |
| Lemma 3.1 (`lem:weights`) | `weights_bound`, `weights_bound_exists` | [Weights.lean:279](MathPaper/UniformTuran/Weights.lean#L279), [WeightsExists.lean:43](MathPaper/UniformTuran/WeightsExists.lean#L43) | **Verified** | Includes existence of maximizer and `M = k(1 - d)` |
| Unweighted directed Turán lemma ([LW, Lemma 6]) | `axiom directed_turan_unweighted` | [LayerDefects.lean:41](MathPaper/UniformTuran/LayerDefects.lean#L41) | **Literature axiom** | Narrowed to unweighted `Fin n` formulation |
| Eq. (3.2) (`eq:CW`, weighted directed Turán) | `theorem directed_turan_weighted` | [LayerDefects.lean:55](MathPaper/UniformTuran/LayerDefects.lean#L55) | **Verified (proved)** | Proved from `directed_turan_unweighted` via support cloning and rational approximation |
| Lemma 3.2 (`lem:one-variance`) | `one_variance` | [Defects.lean:160](MathPaper/UniformTuran/Defects.lean#L160) | **Verified** | Variance bound `4Mη` |
| Lemma 3.3 (`lem:variance`) | `variance_bound` | [VarianceMain.lean:122](MathPaper/UniformTuran/VarianceMain.lean#L122) | **Verified** | Exact constant `24k - 56` |
| Lemma 4.1 (`lem:core-extension`) | `core_extension` | [CoreExtensionMain.lean:23](MathPaper/UniformTuran/CoreExtensionMain.lean#L23) | **Verified** | — |
| Lemma 4.2 (`lem:bip-completion`) | `bip_completion` | [BipCompletion.lean:263](MathPaper/UniformTuran/BipCompletion.lean#L263) | **Verified** | — |
| Lemma 4.3 (`lem:odd-reduction`) | `odd_reduction_of_containsTriangle`, `odd_reduction_triangleFree` | [OddReduction.lean:214](MathPaper/UniformTuran/OddReduction.lean#L214), [232](MathPaper/UniformTuran/OddReduction.lean#L232) | **Verified** | — |
| Proposition 4.4 (`prop:closure`) | `closure_master` | [BipRankBound.lean:283](MathPaper/UniformTuran/BipRankBound.lean#L283) | **Verified** | — |
| Lemma 4.5 (`lem:all-forests`) | `forest_taylor`, `forest_taylor_general` | [ForestCenteredMoment.lean:536](MathPaper/UniformTuran/ForestCenteredMoment.lean#L536), [ForestFunctionalExpansion.lean:40](MathPaper/UniformTuran/ForestFunctionalExpansion.lean#L40) | **Verified** | — |
| Lemma 4.6 (`lem:functional-expansion`) | `functional_expansion_of_sum_identities`, `bkPrime_bound_of_polynomial`, `Jk_le` | [ForestFunctionalExpansion.lean:294](MathPaper/UniformTuran/ForestFunctionalExpansion.lean#L294), [ForestDerivativeBound.lean:94](MathPaper/UniformTuran/ForestDerivativeBound.lean#L94), [ForestJkBound.lean:18](MathPaper/UniformTuran/ForestJkBound.lean#L18) | **Verified** | — |
| Proposition 4.7 (`prop:general-penalty`) | `general_penalty`, `general_penalty_half_complete` | [FinalPenalty.lean:97](MathPaper/UniformTuran/FinalPenalty.lean#L97), [435](MathPaper/UniformTuran/FinalPenalty.lean#L435) | **Verified** | — |
| Lemma 4.8 (`lem:penalty`) | `defect_weighted_sum_le_complete` | [Section5DefectBound.lean:108](MathPaper/UniformTuran/Section5DefectBound.lean#L108) | **Verified** | — |
| Lemma 5.1 (`lem:partition`) | `aux_partition_arcFree_of_isMax_large` | [Section5SupportReduction.lean:501](MathPaper/UniformTuran/Section5SupportReduction.lean#L501) | **Verified** | — |
| Section 5 cloning counterexample | `rem_sec5_cloning_counterexample` | [RemarksAndSmall.lean:598](MathPaper/UniformTuran/RemarksAndSmall.lean#L598) | **Verified** | Standard axioms only |
| Lemma 6.1 (`lem:irreducible`) | `pairFailureCharge_ge_three`, `near_identityMixture_of_charge_le`, `identity_near_mixture_of_charge_le` | [Section7Universal.lean:318](MathPaper/UniformTuran/Section7Universal.lean#L318), [Section6NearEquality.lean:194](MathPaper/UniformTuran/Section6NearEquality.lean#L194), [Section6Rigidity.lean:1137](MathPaper/UniformTuran/Section6Rigidity.lean#L1137) | **Verified** | All `native_decide` removed |
| Lemma 7.1 (`lem:universal`) | `universal_windowFunctional_ge_three` | [Section7Universal.lean:2428](MathPaper/UniformTuran/Section7Universal.lean#L2428) | **Verified** | All `native_decide` removed |
| Lemma 7.2 (`lem:window`) | `windowRigidity_of_windowFunctional_unconditional`, `exists_standardTemplateChain_of_seq` | [Section7Window.lean:12621](MathPaper/UniformTuran/Section7Window.lean#L12621), [WindowGluing.lean:1821](MathPaper/UniformTuran/WindowGluing.lean#L1821) | **Verified** | `paperTestCount_eq_table` uses pure-kernel `decide` |
| Lemma 8.1 (`lem:local`) | `StandardTemplateLocalComparisonTarget`, `standardTemplateLocalComparisonTarget_holds` | [Section7LocalMain.lean:381](MathPaper/UniformTuran/Section7LocalMain.lean#L381), [409](MathPaper/UniformTuran/Section7LocalMain.lean#L409) | **Verified** | Standard axioms only |
| Section 9 weight optimization | `odd_weight_opt_exists` | [OddWeightOpt.lean:1278](MathPaper/UniformTuran/OddWeightOpt.lean#L1278) | **Verified** | — |
| Section 9.1 (`G_k(q, 1)` formulas) | `sec9_1_Gk_one_formulas` | [RemarksAndSmall.lean:788](MathPaper/UniformTuran/RemarksAndSmall.lean#L788) | **Verified** | Standard axioms only |
| Section 9.1 (`k = 4` `Ψ` properties) | `sec9_1_k4_Psi` | [RemarksAndSmall.lean:842](MathPaper/UniformTuran/RemarksAndSmall.lean#L842) | **Verified** | Standard axioms only |
| Section 9.1 (`k = 5` quartic equation) | `sec9_1_k5_quartic` | [RemarksAndSmall.lean:955](MathPaper/UniformTuran/RemarksAndSmall.lean#L955) | **Verified** | Standard axioms only |

### 2.3 Appendix A (Exact Results for `k = 4, 5, 6`)

| Paper Result | Lean Theorem | Location | Status | Notes |
| --- | --- | --- | --- | --- |
| Lemma A.1 (`lem:forest`) | `lem_forest_k4_sharp` | [AppendixACoupling.lean:262](MathPaper/UniformTuran/AppendixACoupling.lean#L262) | **Verified** | Exact `M ≤ 1/3` with `-(1 - 3M)τ`; standard axioms only |
| Lemma A.2 (`lem:moments`) | `I2_le_sharp`, `K_ge_k4`, `P_ge_k4` | [SmallShared.lean:894](MathPaper/UniformTuran/SmallShared.lean#L894), [SmallK4.lean:654](MathPaper/UniformTuran/SmallK4.lean#L654), [1066](MathPaper/UniformTuran/SmallK4.lean#L1066) | **Verified** | Exact coefficients; standard axioms only |
| Proposition A.3 (`prop:penalty`) | `prop_penalty` | [AppendixACoupling.lean:333](MathPaper/UniformTuran/AppendixACoupling.lean#L333) | **Verified** | Public theorem (`M ≤ 1/3`, `M ≤ 24h`); depends only on `directed_turan_unweighted` |
| Proposition A.4 (`prop:coupling`, `Z` form) | `prop_coupling`, `prop_coupling_Z` | [AppendixACoupling.lean:1568](MathPaper/UniformTuran/AppendixACoupling.lean#L1568), [1645](MathPaper/UniformTuran/AppendixACoupling.lean#L1645) | **Verified** | Standard axioms only (zero `native_decide`) |
| Lemma A.5 (`lem:k5-closure`) | `lem_k5_closure` | [DualDP.lean:2961](MathPaper/UniformTuran/DualDP.lean#L2961) | **Verified** | Exact coefficients `(15/2)M + (241/10)M^2` and `4M`; standard axioms only |
| Lemma A.6 (`lem:k5-forests`) | `lem_k5_forests` | [AppendixAK5Exact.lean:1336](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1336) | **Verified** | Exact forest weight decomposition and error terms; standard axioms only |
| Proposition A.7 (`prop:k5-penalty`) | `prop_k5_penalty` | [AppendixAK5Exact.lean:1571](MathPaper/UniformTuran/AppendixAK5Exact.lean#L1571) | **Verified** | Exact penalty; depends only on `directed_turan_unweighted` |
| Lemma A.8 (`lem:six-counts`) | `lem_six_counts` | [AppendixAK6Exact.lean:1365](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1365) | **Verified** | Pure-kernel `decide` (16 × 2,048 packed masks, 14 lanes), zero `native_decide` |
| Appendix A.3 (`J_6(M)` exact formula) | `Jk_6_exact` | [AppendixAK6Exact.lean:1475](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1475) | **Verified** | `7 + 192 M + 2678 M^2 + (60620/3) M^3` |
| Lemma A.9 (`lem:k6-estimates`) | `lem_k6_estimates` | [AppendixAK6Exact.lean:1493](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1493) | **Verified** | Exact closure and functional estimates; standard axioms only |
| Appendix A.3 (`Lambda6` and exact penalty) | `Lambda6`, `Lambda6_150000_lt`, `k6_penalty_exact` | [AppendixAK6Exact.lean:1653-1663](MathPaper/UniformTuran/AppendixAK6Exact.lean#L1653-L1663) | **Verified** | Exact penalty; depends only on `directed_turan_unweighted` |

### 2.4 Section 11 and Appendix B

| Paper Content | Lean Theorem | Location | Status |
| --- | --- | --- | --- |
| Section 11 (`q = 3` lower bound) | `sec11_q3_lower_bound` | [Section11Remarks.lean:304](MathPaper/UniformTuran/Section11Remarks.lean#L304) | **Verified** (`thm_palette` only) |
| Section 11 (`q = 3, k = 4` comparison) | `sec11_q3_k4_comparison` | [Section11Remarks.lean:334](MathPaper/UniformTuran/Section11Remarks.lean#L334) | **Verified** (standard only) |
| Appendix B.1 permutation count formula | `appendixB1_perm_count` | [AppendixBCounts.lean:496](MathPaper/UniformTuran/AppendixBCounts.lean#L496) | **Verified** (standard only) |
| Appendix B.1 even maximum | `appendixB1_even_max` | [AppendixBCounts.lean:607](MathPaper/UniformTuran/AppendixBCounts.lean#L607) | **Verified** (standard only) |
| Appendix B.1 odd maximum | `appendixB1_odd_max` | [AppendixBCounts.lean:656](MathPaper/UniformTuran/AppendixBCounts.lean#L656) | **Verified** (standard only) |
| Appendix B.2 cyclic shift count | `appendixB2_cyclic_shift` | [AppendixBCounts.lean:841](MathPaper/UniformTuran/AppendixBCounts.lean#L841) | **Verified** (standard only) |
| Appendix B.2 ordinary shift count | `appendixB2_ordinary_shift` | [AppendixBCounts.lean:1135](MathPaper/UniformTuran/AppendixBCounts.lean#L1135) | **Verified** (standard only) |
| Appendix B.3 (`k = 5, q = 4` finite check) | `appendixB3_k5_q4_check` | [AppendixBCounts.lean:1870](MathPaper/UniformTuran/AppendixBCounts.lean#L1870) | **Verified** (standard only) |

> The open problems discussed in Section 11 of the paper are not formal propositions and are therefore outside the theorem inventory.

---

## 3. Top-Level `#check` Signatures

Key top-level signatures obtained via `import MathPaper` and `lake env lean --stdin`:

1. **`UniformTuran.thm_main`** ([Statements.lean:25](MathPaper/UniformTuran/Statements.lean#L25), delegating directly to `thm_main_holds k hk`):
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
   - Quantifier order: `k` → `4 ≤ k` → `∃ q0` (independent of `F`) → every finite simple graph `F` with at least one edge and `q0 ≤ qOf F`.
   - Even and odd cases match `Bk k (qOf F)` and `Gk k (qOf F) xstar`; `xstar` includes global maximization, `[1/2, 3/2]` containment, the stationary equation, the density equality, and both uniqueness statements.

2. **`UniformTuran.thm_general`** ([Statements.lean:42](MathPaper/UniformTuran/Statements.lean#L42), delegating to `thm_general_holds k hk`):
   ```lean
   ∀ (k : ℕ), 4 ≤ k →
     ∀ {β : Type u_1} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
       (∃ u v, F.Adj u v) → Qk k ≤ qOf F →
         uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
         (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F))
   ```

3. **`UniformTuran.thm_general_small`** ([Statements.lean:50](MathPaper/UniformTuran/Statements.lean#L50), delegating to `thm_general_small_holds k hk`):
   ```lean
   ∀ (k : ℕ), k = 4 ∨ k = 5 ∨ k = 6 →
     ∀ {β : Type u_1} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
       (∃ u v, F.Adj u v) → explicitThreshold k ≤ qOf F →
         uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
         (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F))
   ```
   - `explicitThreshold` evaluates to `4 => 1300`, `5 => 8400`, `6 => 150000`.

4. **`UniformTuran.thm_DP`** ([DualDP.lean:3032](MathPaper/UniformTuran/DualDP.lean#L3032)):
   ```lean
   ∀ (k : ℕ), 4 ≤ k →
     (∀ q : ℕ, Even q → 8 * 2 ^ k.choose 2 ≤ q → ↑(dualDPColorFunction k q) = Pj k ↑q) ∧
     (k = 5 → ∀ q : ℕ, Even q → 10 ≤ q → ↑(dualDPColorFunction 5 q) = Pj 5 ↑q) ∧
     ∃ q0, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q → ↑(dualDPColorFunction k q) = Wk k q 1
   ```

5. **`UniformTuran.cor_loss`** ([AsymptoticLoss.lean:1794](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794)):
   - Four conjuncts match `eq:loss`, `eq:xstar`, `eq:gain`, and `eq:asymptotic`.

6. **`UniformTuran.cor_degree`** ([AlgebraicDegree.lean:1473](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473)):
   - Exact triples `(k, p, r, d) = (4, 7, 0, 3), (5, 5, 2, 4), (6, 7, 5, 5)`.

7. **`UniformTuran.cor_unimarg`** ([UniformMarginals.lean:308](MathPaper/UniformTuran/UniformMarginals.lean#L308)):
   - Parameterized by `m : ℕ, 3 ≤ m` (corresponding to `k = m + 1 ≥ 4`), giving exact upper bounds and attainability for `eventProb μ (GoodWord (R_id m q))` under uniform marginals.

8. **`UniformTuran.standardTemplateLocalComparisonTarget_holds`** ([Section7LocalMain.lean:409](MathPaper/UniformTuran/Section7LocalMain.lean#L409)):
   - Proves `StandardTemplateLocalComparisonTarget` ([Section7LocalMain.lean:381](MathPaper/UniformTuran/Section7LocalMain.lean#L381)), establishing
     $$d(\mu_n) \le d(\nu_{0,n}) - \left(\tfrac12 - \varepsilon\right)X_0 - (1-\varepsilon)q_n^{-3}R_n.$$

---

## 4. Core Definition Alignment

| Paper Symbol | Lean Definition | Location | Alignment |
| --- | --- | --- | --- |
| `q = χ(F) - 1` | `qOf F := (F.chromaticNumber).toNat - 1` | [StatementDefs.lean:18](MathPaper/UniformTuran/StatementDefs.lean#L18) | Exact (finite graphs with an edge satisfy `χ(F) ≥ 2`) |
| `S_F^(k)` | `suspension F k` on `β ⊕ Fin (k - 2)` | [Basic.lean:77](MathPaper/UniformTuran/Basic.lean#L77) | Exact |
| `π_u^(k-2)(G)` | `uniformTuránDensity k G` | [Basic.lean:35-63](MathPaper/UniformTuran/Basic.lean#L35-L63) | Exact (`IsDense` quantifies over all `J`, while `kCoreEdges k J` reads only `(k - 2)`-subsets) |
| `P_j(y)` | `Pj j y` (via `Nat.stirlingSecond j i`) | [Polynomials.lean:24](MathPaper/UniformTuran/Polynomials.lean#L24) | Exact |
| `b_k(h), B_k(q)` | `bk k h`, `Bk k q` | [Polynomials.lean:29-32](MathPaper/UniformTuran/Polynomials.lean#L29-L32) | Exact (all theorems invoke `h > 0`) |
| `W(x), G(x)` | `Wk k q x`, `Gk k q x` | [Polynomials.lean:35-44](MathPaper/UniformTuran/Polynomials.lean#L35-L44) | Exact |
| `Q_k` | `Qk k` | [Polynomials.lean:48-60](MathPaper/UniformTuran/Polynomials.lean#L48-L60) | Matches `eq:constants` and `eq:general-threshold` |
| `explicitThreshold` | `4 => 1300, 5 => 8400, 6 => 150000, _ => 0` | [StatementDefs.lean:31](MathPaper/UniformTuran/StatementDefs.lean#L31) | Exact |
| Maximizer condition for `x_*` | `IsOddMaximizer k q x` | [StatementDefs.lean:27](MathPaper/UniformTuran/StatementDefs.lean#L27) | Exact |
| Stationary equation `(1.4)` | `stationaryEquation k q x` | [StatementDefs.lean:23](MathPaper/UniformTuran/StatementDefs.lean#L23) | Exact |
| Allowed-word event | `GoodWord R c` | [Weights.lean:24](MathPaper/UniformTuran/Weights.lean#L24) | Exact |
| Identity gauge relation | `R_id m q` | [MarginalCorrection.lean:28](MathPaper/UniformTuran/MarginalCorrection.lean#L28) | Exact |
| Gauge density and bad probability | `rowGaugeDensity P μ`, `rowGaugeBadProb P μ H` | [Section7LocalExact.lean:4141](MathPaper/UniformTuran/Section7LocalExact.lean#L4141), [4264](MathPaper/UniformTuran/Section7LocalExact.lean#L4264) | Exact |
| Standard template chain | `StandardTemplateChain p P` | [Section7LocalExact.lean:10789](MathPaper/UniformTuran/Section7LocalExact.lean#L10789) | Exact |
| Full `q`-fold DP cover & dual color function | `FullDPCover`, `IsDPColoring`, `dpColoringCount`, `dualDPColorFunction` | [DualDP.lean:27-48](MathPaper/UniformTuran/DualDP.lean#L27-L48) | Exact |

---

## 5. Build Verification, Static Scan, and Axiom Inventory

### 5.1 Build and Clean-Extraction Cold Compilation
- Root check: `LEAN_NUM_THREADS=1 lake env lean MathPaper.lean` → **exit 0**.
- Transitive `.olean` freshness: `TOTAL_IMPORTED = 170`, **`TOTAL_STALE = 0`**.
- **Clean-extraction cold build test (2026-12-29)**:
  - The 180-file release ZIP was extracted into a fresh empty directory (no `.lake/`, no project `.olean` files); toolchain resolved to `Lean 4.37.1` / `Lake 5.0.0`.
  - In the test environment, two attempts of `lake exe cache get` failed with a network reset reaching GitHub (`fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Recv failure: Connection was reset`, exit `1`). Rather than bypassing or fabricating a download, only the matching pre-fetched `.lake/packages` matching `lake-manifest.json` (with zero project `.olean` files) was mounted for the cold build.
  - `python scripts/build_all.py -j 3 --check-axioms`:
    - `BUILD_OK: 170 modules (170 built, 0 skipped) in 885.0s`
    - `ROOT_CHECK_OK (5.4s)`
    - `AXIOM_CHECK_OK: 36/36 theorems verified (24 standard-only, 12 using allowed literature axioms, 5.3s)`
    - Total elapsed time: `900.7s`, exit `0`.
  - Follow-up root check inside the extracted directory: `lake env lean MathPaper.lean` → exit `0` (`9.6s`).
- **Build note**: Lean `v4.37.1` triggers exponential `.trace` file duplication under `lake build MathPaper`; use [build_all.py](scripts/build_all.py) (see [README.md](README.md)).

### 5.2 Static Scan (Comment-Stripped, All 170 Imported Modules)
- `AXIOM_COUNT = 2`:
  1. [LayerDefects.lean:41](MathPaper/UniformTuran/LayerDefects.lean#L41): `axiom directed_turan_unweighted` (Lamaison–Wu Lemma 6, unweighted directed Turán density)
  2. [PaletteTheorem.lean:28](MathPaper/UniformTuran/PaletteTheorem.lean#L28): `axiom thm_palette` ([LSWZ, Thm 1.4], uniform Turán density to palette reduction)
- `CODE_HIT_native_decide = 0`
- `CODE_HIT_sorry = 0`
- `CODE_HIT_admit = 0`
- `CODE_HIT_unsafe = 0`
- `CODE_HIT_implemented_by = 0`
- `CODE_HIT_extern = 0`

> Note: [AppendixAK6Exact.lean](MathPaper/UniformTuran/AppendixAK6Exact.lean) verifies all `2^15 = 32,768` subgraphs of `K_6` using pure-kernel `decide` across 16 packed chunks of 2,048 masks each (14 lanes, zero `native_decide`), yielding the verified packed total `34498756414184463551994573669936259777641999193818988545`.

### 5.3 `#print axioms` Report for All 36 Core Theorems (`import MathPaper`, exit `0`)

Zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler` appear in any theorem:

| Theorem | Axioms |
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

## 6. Proof-Chain Connectivity

No wrapper-only or mismatched surrogate proofs were found:

- **`thm_general_holds`** ([TheoremGeneral.lean:536](MathPaper/UniformTuran/TheoremGeneral.lean#L536)): chains `thm_palette` → `auxLoopless_of_admissible` / `auxTFree_of_admissible` → `weights_bound_exists` → `layerA0_nonneg` / `layerA0_le_two_mul_layerT` → `general_penalty_half_complete` (via `closure_master`, `functional_expansion_of_sum_identities`, and `variance_bound`); even lower bounds use `even_lower_bound_chromatic`.
- **`thm_general_small_holds`** ([TheoremGeneralSmall.lean:17](MathPaper/UniformTuran/TheoremGeneralSmall.lean#L17)): invokes `admissible_palette_density_le_Bk_4`, `admissible_palette_density_le_Bk_5`, and `admissible_palette_density_le_Bk_6`, complemented by the exported exact appendix theorems `prop_penalty`, `lem_k5_forests`, `prop_k5_penalty`, `lem_six_counts`, `lem_k6_estimates`, and `k6_penalty_exact`.
- **`thm_main_holds`** ([TheoremMain.lean:810](MathPaper/UniformTuran/TheoremMain.lean#L810)): delegates the even case to `thm_general_holds` and connects the odd case through `odd_weight_opt_exists`, `odd_lower_bound_of_odd` (using the proved theorem `thm_palette_weighted`), `thm_palette`, and `odd_palette_density_le_Gk_of_aux` (Sections 3–9 including `standardTemplateLocalComparisonTarget_holds`).
- **`thm_DP`** ([DualDP.lean:3032](MathPaper/UniformTuran/DualDP.lean#L3032)): uses `closure_dpCover`, `lem_k5_closure` (exact coefficients), `pGraph_triangle_coverRel`, and `omegaComponent_fourCycle_coverRel`.
- **`cor_loss`** ([AsymptoticLoss.lean:1794](MathPaper/UniformTuran/AsymptoticLoss.lean#L1794)), **`cor_degree`** ([AlgebraicDegree.lean:1473](MathPaper/UniformTuran/AlgebraicDegree.lean#L1473)), and **`cor_unimarg`** ([UniformMarginals.lean:308](MathPaper/UniformTuran/UniformMarginals.lean#L308)): call their respective main theorems and algebraic/combinatorial modules directly, with zero `native_decide` dependencies.

---

## 7. Minor Definitional Equivalences and External Boundaries

- **Harmless definitional equivalences**:
  1. `IsDense` ([Basic.lean:42](MathPaper/UniformTuran/Basic.lean#L42)) quantifies over all `J : Hypergraph α`, while `kCoreEdges k J` reads only `(k - 2)`-subsets, so it is mathematically equivalent to the `(k - 2)`-uniform formulation.
  2. `bk k 0 = 0` ([Polynomials.lean:29](MathPaper/UniformTuran/Polynomials.lean#L29)); every theorem evaluates `bk` only at `h > 0`.
  3. `cor_unimarg` is parameterized by `m = k - 1 ≥ 3`, equivalent to `k ≥ 4`.
  4. The second and third conjuncts of `cor_loss` quantify universally over `xstar ∈ [1/2, 3/2]` satisfying `stationaryEquation`; combined with existence and uniqueness from `thm_main`, this is equivalent to the paper statement.
- **Explicit external boundaries**: Only the two literature axioms `thm_palette` and `directed_turan_unweighted`, plus the non-propositional open problems in Section 11. The unimported legacy file `ForestTaylorBase.lean` has been removed from the release tree.

---

## 8. Evolution Summary

| Metric | Initial Baseline | After Axiom & Kernel Revisions | Final Release |
| --- | :---: | :---: | :---: |
| Imported modules (incl. `MathPaper.lean`) | 163 | 163 | **170** (113,084 LOC) |
| Custom `axiom` declarations | 3 | **2** | **2** |
| `native_decide` call sites | 10 (34 axioms) | **0 (0 axioms)** | **0 (0 axioms)** |
| `sorry` / `admit` / `unsafe` / `@[implemented_by]` / `@[extern]` | 0 | **0** | **0** |
| Stale `.olean` files | 4 | **0** | **0** |
| Exact Appendix A/B & remark coverage | Partial | Exported `prop_penalty`, `lem_k5_closure` | **Complete (+5 modules / 20 core theorems)** |

---

## 9. Final Verdict

- **A. Verified exact correspondence**: All main theorems, corollaries, Section 8 local comparison, exact Appendix A.1/A.2/A.3 counts and penalties, Remark `rem:small`, the Section 5 cloning counterexample, Section 9.1 explicit formulas, Section 11 `q = 3` lower bound and comparison, and Appendix B.1/B.2/B.3 finite enumerations (36 core verified theorems, 24 using standard Lean axioms only).
- **B. Compiled but unverified against the paper**: **None**.
- **C. External unformalized boundaries**: Only the two cited literature axioms (`thm_palette` and `directed_turan_unweighted`) and the non-propositional open problems in Section 11.
- **D. Overall conclusion**: Conditional solely on the two explicitly documented literature axioms, every numbered result, exact appendix estimate/count, remark, counterexample, and finite check of *Uniform Turán densities of graph suspensions* is consistently formalized in Lean 4 with zero `sorry`, zero `native_decide`, zero stale `.olean` files, and full readiness for public archiving.
