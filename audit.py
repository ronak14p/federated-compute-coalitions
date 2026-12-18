"""Audit the source tree and the kernel dependencies of every named result."""
from pathlib import Path
import re
import subprocess

if not __debug__:
    raise RuntimeError("Audit requires assertions")

root = Path(__file__).resolve().parent
sources = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts)
allowed = {"propext", "Classical.choice", "Quot.sound"}
ban = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|opaque|extern)\b")
names = []
for path in sources:
    src = path.read_text()
    assert not ban.search(src), path
    found = re.findall(r"^theorem\s+(\w+)", src, re.M)
    assert len(found) == len(re.findall(r"\btheorem\b", src)), path
    names.extend("FederatedComputeCoalitions." + n for n in found)
assert 45 <= len(names) <= 65 and len(set(names)) == len(names)
query = "import FederatedComputeCoalitions\n" + "".join(
    "#print axioms " + name + "\n" for name in names)
run = subprocess.run(["nice", "-n", "15", "lake", "env", "lean", "--stdin"],
    input=query, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=root, text=True)
(root / "lean_check.log").write_text(run.stdout)
run.check_returncode()
results = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", run.stdout)
assert sorted(n for n, _ in results) == sorted(names), run.stdout[:500]
used = set()
for name, body in results:
    deps = {a.strip() for a in body.split(",") if a.strip()}
    assert deps <= allowed, (name, deps)
    used.update(deps)
print(f"PASS {len(results)}/{len(names)} theorems in {len(sources)} Lean files. Dependencies: {sorted(used)}")
tex = (root / "main.tex").read_text()
table = tex.split(r"\begin{longtable}", 1)[1].split(r"\end{longtable}", 1)[0]
mapped = [name.strip() for group in re.findall(r"\\texttt\{([^}]+)\}", table)
          for name in group.split(",")]
assert sorted(mapped) == sorted(n.split(".")[-1] for n in names)
labels = re.findall(r"\\label\{([^}]+)\}", tex)
assert set(labels) == set(re.findall(r"\\ref\{([^}]+)\}", table))
print(f"PASS manuscript map: {len(mapped)} declarations, {len(labels)} numbered results")
