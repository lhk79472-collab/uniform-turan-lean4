#!/usr/bin/env python3
"""Cross-platform topological builder and axiom verifier for MathPaper (Lean v4.37.1).

Avoids Lake v4.37.1's exponential `.trace` file bug when running `lake build MathPaper`
by invoking `lean` directly in topological DAG order using the environment returned by
`lake env`, with `LEAN_NUM_THREADS=1` per process.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time
from collections import deque
from pathlib import Path

LEAN_FLAGS = [
    "-R", ".",
    "-D", "pp.unicode.fun=true",
    "-D", "relaxedAutoImplicit=false",
    "-D", "maxSynthPendingDepth=3",
]

CORE_THEOREMS = [
    "UniformTuran.thm_main",
    "UniformTuran.thm_general",
    "UniformTuran.thm_general_small",
    "UniformTuran.thm_DP",
    "UniformTuran.cor_loss",
    "UniformTuran.cor_degree",
    "UniformTuran.cor_unimarg",
    "UniformTuran.standardTemplateLocalComparisonTarget_holds",
    "UniformTuran.lem_forest_k4_sharp",
    "UniformTuran.I2_le_sharp",
    "UniformTuran.K_ge_k4",
    "UniformTuran.P_ge_k4",
    "UniformTuran.prop_penalty",
    "UniformTuran.prop_coupling",
    "UniformTuran.prop_coupling_Z",
    "UniformTuran.lem_k5_closure",
    "UniformTuran.lem_k5_forests",
    "UniformTuran.prop_k5_penalty",
    "UniformTuran.lem_six_counts",
    "UniformTuran.lem_k6_estimates",
    "UniformTuran.k6_penalty_exact",
    "UniformTuran.rem_small_q1",
    "UniformTuran.rem_small_k3_pullback",
    "UniformTuran.rem_small_k3_lower",
    "UniformTuran.rem_sec5_cloning_counterexample",
    "UniformTuran.sec9_1_Gk_one_formulas",
    "UniformTuran.sec9_1_k4_Psi",
    "UniformTuran.sec9_1_k5_quartic",
    "UniformTuran.sec11_q3_lower_bound",
    "UniformTuran.sec11_q3_k4_comparison",
    "UniformTuran.appendixB1_perm_count",
    "UniformTuran.appendixB1_even_max",
    "UniformTuran.appendixB1_odd_max",
    "UniformTuran.appendixB2_cyclic_shift",
    "UniformTuran.appendixB2_ordinary_shift",
    "UniformTuran.appendixB3_k5_q4_check",
]

ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "UniformTuran.thm_palette",
    "UniformTuran.directed_turan_unweighted",
}


def discover_dag(root: Path, entry_module: str = "MathPaper") -> tuple[dict[str, list[str]], dict[str, Path]]:
    deps: dict[str, list[str]] = {}
    paths: dict[str, Path] = {}
    queue: deque[str] = deque([entry_module])
    import_re = re.compile(r"^import\s+(MathPaper(?:\.[A-Za-z0-9_]+)*)", re.M)

    while queue:
        mod = queue.popleft()
        if mod in deps:
            continue
        lean_file = root.joinpath(*mod.split(".")).with_suffix(".lean")
        if not lean_file.is_file():
            raise FileNotFoundError(f"Missing imported module {mod}: {lean_file}")
        paths[mod] = lean_file
        text = lean_file.read_text(encoding="utf-8")
        # Strip line comments before scanning imports
        cleaned = "\n".join(line.split("--", 1)[0] for line in text.splitlines())
        imps = list(dict.fromkeys(import_re.findall(cleaned)))
        deps[mod] = imps
        for imp in imps:
            if imp not in deps:
                queue.append(imp)
    return deps, paths


def get_lake_env(root: Path, olean_root: Path) -> tuple[str, dict[str, str]]:
    cmd = ["lake", "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"]
    proc = subprocess.run(cmd, cwd=root, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"`lake env` failed with exit code {proc.returncode}")
    env = json.loads(proc.stdout.strip().splitlines()[-1])
    lean_exe = env.get("LEAN") or "lean"
    env["LEAN_NUM_THREADS"] = "1"
    olean_str = str(olean_root.resolve())
    existing_path = env.get("LEAN_PATH", "")
    parts = [p for p in existing_path.split(os.pathsep) if p]
    if olean_str not in parts:
        env["LEAN_PATH"] = os.pathsep.join([olean_str] + parts)
    return lean_exe, env


def compile_module(
    mod: str,
    lean_file: Path,
    olean_file: Path,
    root: Path,
    lean_exe: str,
    env: dict[str, str],
) -> tuple[str, float, int, str, str]:
    olean_file.parent.mkdir(parents=True, exist_ok=True)
    cmd = [lean_exe, *LEAN_FLAGS, "-o", str(olean_file), str(lean_file.relative_to(root))]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    elapsed = time.monotonic() - t0
    return mod, elapsed, proc.returncode, proc.stdout, proc.stderr


def is_up_to_date(
    mod: str,
    paths: dict[str, Path],
    deps: dict[str, list[str]],
    olean_map: dict[str, Path],
) -> bool:
    of = olean_map[mod]
    if not of.is_file():
        return False
    om = of.stat().st_mtime
    if paths[mod].stat().st_mtime > om:
        return False
    for d in deps[mod]:
        dof = olean_map[d]
        if not dof.is_file() or dof.stat().st_mtime > om:
            return False
    return True


def run_axiom_check(root: Path, lean_exe: str, env: dict[str, str]) -> int:
    print("=== Checking #print axioms for 36 core theorems ===", flush=True)
    lines = ["import MathPaper"]
    for thm in CORE_THEOREMS:
        lines.append(f"#print axioms {thm}")
    script = "\n".join(lines) + "\n"
    t0 = time.monotonic()
    proc = subprocess.run(
        [lean_exe, "--stdin"],
        cwd=root,
        env=env,
        input=script,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        print(f"AXIOM_CHECK_FAILED (exit={proc.returncode}, {elapsed:.1f}s)", flush=True)
        return proc.returncode

    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", proc.stdout, re.S)
    if len(found) != len(CORE_THEOREMS):
        sys.stderr.write(proc.stdout)
        print(f"ERROR: expected {len(CORE_THEOREMS)} axiom reports, got {len(found)}", flush=True)
        return 1

    std_only = 0
    unexpected: list[tuple[str, list[str]]] = []
    for name, raw_axs in found:
        axs = [a.strip() for a in re.sub(r"\s+", " ", raw_axs).split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            unexpected.append((name, bad))
        if set(axs).issubset({"propext", "Classical.choice", "Quot.sound"}):
            std_only += 1

    if unexpected:
        for name, bad in unexpected:
            print(f"UNEXPECTED_AXIOMS {name}: {bad}", flush=True)
        return 1

    print(
        f"AXIOM_CHECK_OK: {len(found)}/{len(CORE_THEOREMS)} theorems verified "
        f"({std_only} standard-only, {len(found) - std_only} using allowed literature axioms, {elapsed:.1f}s)",
        flush=True,
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and verify all MathPaper Lean 4 modules in DAG order.")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="Maximum concurrent Lean processes (default: 1).")
    parser.add_argument("--force", action="store_true", help="Rebuild all modules even if .olean is up to date.")
    parser.add_argument("--check-axioms", action="store_true", help="Also run #print axioms on all 36 core theorems.")
    args = parser.parse_args()

    if args.jobs < 1:
        parser.error("--jobs must be >= 1")

    root = Path(__file__).resolve().parent.parent
    olean_root = root / ".lake" / "build" / "lib" / "lean"
    olean_root.mkdir(parents=True, exist_ok=True)

    deps, paths = discover_dag(root, "MathPaper")
    olean_map = {
        mod: olean_root.joinpath(*mod.split(".")).with_suffix(".olean")
        for mod in deps
    }
    total = len(deps)
    print(f"Discovered {total} modules rooted at MathPaper.lean", flush=True)

    lean_exe, env = get_lake_env(root, olean_root)
    t_start = time.monotonic()

    # Build reverse adjacency and in-degree counts
    rdeps: dict[str, list[str]] = {mod: [] for mod in deps}
    indeg: dict[str, int] = {}
    for mod, dlist in deps.items():
        indeg[mod] = len(dlist)
        for d in dlist:
            rdeps[d].append(mod)

    ready: deque[str] = deque(sorted(m for m, deg in indeg.items() if deg == 0))
    in_flight: dict[concurrent.futures.Future, str] = {}
    done_count = 0
    built_count = 0
    skipped_count = 0
    built_mods: set[str] = set()

    def mark_done(mod: str) -> None:
        for nxt in sorted(rdeps[mod]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while done_count < total:
            # Skip already up-to-date modules immediately on the main thread
            progressed = True
            while progressed:
                progressed = False
                deferred: deque[str] = deque()
                while ready:
                    mod = ready.popleft()
                    dep_rebuilt = any(d in built_mods for d in deps[mod])
                    if (not args.force) and (not dep_rebuilt) and is_up_to_date(mod, paths, deps, olean_map):
                        done_count += 1
                        skipped_count += 1
                        print(f"[{done_count:3d}/{total}] SKIP {mod}", flush=True)
                        mark_done(mod)
                        progressed = True
                    else:
                        deferred.append(mod)
                ready = deferred

            while ready and len(in_flight) < args.jobs:
                mod = ready.popleft()
                fut = pool.submit(compile_module, mod, paths[mod], olean_map[mod], root, lean_exe, env)
                in_flight[fut] = mod

            if not in_flight:
                if done_count < total:
                    raise RuntimeError("Dependency deadlock or cycle detected in MathPaper import graph.")
                break

            completed, _ = concurrent.futures.wait(
                in_flight.keys(),
                return_when=concurrent.futures.FIRST_COMPLETED,
            )
            for fut in completed:
                mod = in_flight.pop(fut)
                mname, elapsed, rc, out, err = fut.result()
                if rc != 0:
                    print(f"FAIL {mname} (exit={rc}, {elapsed:.1f}s)", flush=True)
                    if out:
                        sys.stderr.write(out)
                    if err:
                        sys.stderr.write(err)
                    for pending in in_flight:
                        pending.cancel()
                    return rc
                done_count += 1
                built_count += 1
                built_mods.add(mname)
                print(f"[{done_count:3d}/{total}] OK {mname} ({elapsed:.1f}s)", flush=True)
                mark_done(mname)

    build_elapsed = time.monotonic() - t_start
    print(
        f"BUILD_OK: {total} modules ({built_count} built, {skipped_count} skipped) in {build_elapsed:.1f}s",
        flush=True,
    )

    # Final root check without -o
    print("=== Final root check: MathPaper.lean ===", flush=True)
    t_root = time.monotonic()
    root_proc = subprocess.run(
        [lean_exe, *LEAN_FLAGS, "MathPaper.lean"],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    root_elapsed = time.monotonic() - t_root
    if root_proc.returncode != 0:
        sys.stderr.write(root_proc.stdout)
        sys.stderr.write(root_proc.stderr)
        print(f"ROOT_CHECK_FAILED (exit={root_proc.returncode}, {root_elapsed:.1f}s)", flush=True)
        return root_proc.returncode
    print(f"ROOT_CHECK_OK ({root_elapsed:.1f}s)", flush=True)

    if args.check_axioms:
        return run_axiom_check(root, lean_exe, env)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
