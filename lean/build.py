"""Verify the project inventory and optionally compile a slice."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
OUT = ROOT / ".lake/build/lib/lean"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([\w.]+)")


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def relative(name):
    return Path(*name.split("."))


def prepare():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text("utf8"))
    libs = {lib["name"]: lib for lib in config["lean_lib"]}
    lock = json.loads((ROOT / "lake-manifest.json").read_text("utf8"))
    pins = {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
    require(len(pins) == 9 and all(re.fullmatch("[a-f0-9]{40}", v) for v in pins.values())
            and pins["mathlib"] == config["require"][0]["rev"], "invalid dependency lock")
    with (ROOT / "sources.tsv").open(encoding="utf8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    modules = {}
    paths = set()
    for row in rows:
        name, path = row["module"], row["path"]
        require(re.fullmatch(r"\w+(\.\w+)*", name) and name not in modules
                and path.casefold() not in paths, f"invalid or duplicate module {name}")
        paths.add(path.casefold())
        src = (ROOT / path).resolve()
        require(src.is_relative_to(ROOT) and src.suffix == ".lean", f"bad source path {path}")
        data = src.read_bytes()
        require(hashlib.sha256(data).hexdigest() == row["sha256"], f"source changed: {path}")
        lib = libs["Modularity" if row["group"] == "ModularityPort" else row["group"]]
        require(name in lib["globs"] or any(name.startswith(r + ".") for r in lib["roots"]),
                f"Lake target missing for {name}")
        base = ROOT
        target = base / relative(name).with_suffix(".lean")
        require(src == target, f"wrong source location: {path}")
        imports = {m for m in IMPORT.findall(data.decode("utf8"))
                   if m.split(".")[0] not in {"Lean", "Mathlib", "Init", "Std"}}
        require(imports <= modules.keys(), f"missing or out-of-order imports in {name}: {imports - modules.keys()}")
        modules[name] = imports, base, target, lib
    tracked = {p.relative_to(ROOT).as_posix().casefold() for p in
               (ROOT / "ReciprocalSums").rglob("*.lean")}
    require(tracked == {p for p in paths if p.startswith("reciprocalsums/")},
            "unlisted project sources or missing files")
    pending = ["ReciprocalSums"]
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(modules[name][0])
    require(len(modules) == 5545 and seen == modules.keys(), "unexpected paper closure")
    print(f"Verified {len(modules)} sources and {len(pins)} dependency pins", flush=True)
    return modules


def sections(modules):
    """Identify the subgraph that can be built before the three upstream libraries."""
    result = {}
    for name, (imports, _, _, lib) in modules.items():
        group = lib["name"]
        if group not in ("Modularity", "Dirichlet", "Progressions"):
            group = "Independent" if all(result[m] == "Independent" for m in imports) else "Paper"
        result[name] = group
    return result


def compile_range(modules, start, end, jobs):
    names = list(modules)
    require(0 <= start < end <= len(names) and jobs > 0, "invalid slice or job count")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.36.0," in version, version)
    require(os.environ.get("LEAN_PATH"), "run the compiler through lake env")
    print(version, flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(OUT) + os.pathsep + os.environ["LEAN_PATH"]
    for n in names[:start]:
        require((OUT / relative(n).with_suffix(".olean")).is_file(), f"missing previous output: {n}")
    current = set(names[start:end])
    graph = TopologicalSorter({n: modules[n][0] & current for n in names[start:end]})
    graph.prepare()

    def build(name):
        _, base, src, lib = modules[name]
        dest = OUT / relative(name).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        flags = [f"-D{k}={str(v).lower()}" for k, v in lib.get("leanOptions", {}).items()]
        cmd = ["lean", *lib["moreLeanArgs"], *flags, "-R", str(base), "-o", str(dest), str(src)]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or not dest.exists():
            print(result.stdout.decode("utf8", errors="replace"), flush=True)
            print(f"failed to compile {name} (exit {result.returncode})", flush=True)
            return False
        return True

    active, ready = {}, []
    failed, blocked = set(), set()
    completed = start
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            # Propagate a failure only to its descendants. Finish unrelated work
            # in this slice so a single run can diagnose multiple errors.
            for n in graph.get_ready():
                if modules[n][0] & (failed | blocked):
                    blocked.add(n)
                    graph.done(n)
                else:
                    ready.append(n)
            while ready and len(active) < jobs:
                n = ready.pop(0)
                active[pool.submit(build, n)] = n
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                name = active.pop(task)
                graph.done(name)
                if not task.result():
                    failed.add(name)
                    continue
                completed += 1
                print(f"[{completed}/{end}] {name}", flush=True)
    if failed:
        raise SystemExit(f"{len(failed)} failed, {len(blocked)} blocked: {', '.join(sorted(failed))}")


if __name__ == "__main__":
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compile", action="store_true", help="build after checking the inventory")
    parser.add_argument("--section", choices=["Independent", "Modularity", "Dirichlet", "Progressions", "Paper"])
    parser.add_argument("--start", type=int, default=0, help="first module index (zero-based)")
    parser.add_argument("--end", type=int, help="exclusive upper bound")
    parser.add_argument("-j", type=int, default=2, help="maximum concurrent Lean processes")
    args = parser.parse_args()
    project = prepare()
    if args.compile:
        if args.section:
            assigned = sections(project)
            chosen = {n: row for n, row in project.items() if assigned[n] == args.section}
            for n, (imports, *_) in chosen.items():
                for dep in imports - chosen.keys():
                    require((OUT / relative(dep).with_suffix(".olean")).is_file(),
                            f"{n} requires an earlier section: {dep}")
            project = chosen
        compile_range(project, args.start, args.end or len(project), args.j)
