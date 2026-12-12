"""Run via lake env python verify.py with Python 3.10+ and the pinned packages."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
env = os.environ.copy()

def run(*args, show=None):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    log = "$ " + (show or " ".join(map(str, args))) + "\n"
    log += proc.stdout.decode("utf8").replace("\r\n", "\n")
    log += "exit " + str(proc.returncode) + "\n"
    if proc.returncode:
        raise SystemExit(log)
    return log

def check(cond, message):
    if not cond:
        raise SystemExit(message)

for tool in ("lean", "lake"):
    print(run(tool, "--version"), end="")
manifest = json.loads(Path("lake-manifest.json").read_text("utf8"))
pkgs = root / manifest["packagesDir"]
for pkg in manifest["packages"]:
    repo = pkgs / pkg["name"]
    rev = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    check(rev == pkg["rev"], f"Pin mismatch {pkg['name']}")
    print(pkg["name"], rev)

src = {p.with_suffix("").as_posix().replace("/", "."): p for p in
       [Path("ZTower.lean"), *sorted(Path("ZTower").rglob("*.lean"))]}
deps = {}
public = []
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|run_tac|elab|macro|opaque)\b|ofReduce(Bool|Nat)|sorryAx")
for mod, path in src.items():
    body = path.read_text("utf8")
    check(not bad.search(body), f"Suspicious source token in {mod}")
    for opt in re.findall(r"^set_option (.*)$", body, re.M):
        check(opt in ("maxRecDepth 4096 in", "maxHeartbeats 800000 in"), f"Option: {opt}")
    deps[mod] = set(re.findall(r"^import (ZTower\S*)", body, re.M))
    for line in body.splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        if line.startswith("theorem "):
            public.append(ns + "." + line.split()[1])
audit = Path("Audit.lean").read_text("utf8")
check(sorted(public) == sorted(re.findall(r"^#print axioms (\S+)", audit, re.M)),
      "Incomplete statement audit")
check(sorted(public) == sorted(re.findall(r"^#check @(\S+)", audit, re.M)),
      "Incomplete signature audit")
print(len(public), "public theorem statements covered")
for f in [*src.values(), *map(Path, ("Audit.lean", "Replay.lean", "verify.py", "lakefile.toml",
                                    "lean-toolchain", "lake-manifest.json"))]:
    digest = hashlib.sha256(f.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    print(digest, f.as_posix())
print("Source checks passed. SHA-256 above uses LF.", flush=True)

# Include only rebuilt project files and dependency output. Build in dependency order.
with tempfile.TemporaryDirectory(dir=".lake", prefix="replay-") as td:
    out = Path(td).resolve()
    (out / "ZTower").mkdir()
    external = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep)
                if p and pkgs.resolve() in Path(p).resolve().parents]
    check(external, "Use lake env python verify.py")
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + external)
    order = []
    def build(mod):
        f = src[mod]
        dest = f.with_suffix(".olean")
        return run("lean", "-DwarningAsError=true", "-o", out / dest, f,
                   show=f"lean -DwarningAsError=true -o <fresh>/{dest.as_posix()} {f.as_posix()}")

    with ThreadPoolExecutor(max_workers=4) as pool:
        while len(order) < len(src):
            ready = sorted(m for m in src if m not in order and deps[m] <= set(order))
            check(ready, "Missing module or circular import")
            for log in pool.map(build, ready):
                print(log, end="", flush=True)
            order.extend(ready)
    print(run("lean", "-DwarningAsError=true", "Audit.lean"), end="", flush=True)
    print(run("lean", "-DwarningAsError=true", "--run", "Replay.lean", *order), end="")
print("PASS")
