#!/usr/bin/env bash
# Reproduce the bridge without mixing .oleans from different Lean releases.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/kinfinity-coherence.XXXXXXXX")
pin=415ef023cfb40bceec920ede661e5f2fc68ae583
echo "Scratch build: $work"
mkdir "$work/source" "$work/build"
curl -fsSL --retry 2 "https://codeload.github.com/Arthur742Ramos/HigherLambdaModel/tar.gz/$pin" -o "$work/source.tar.gz"
tar -xzf "$work/source.tar.gz" --strip-components=1 -C "$work/source"
cd "$work/build"
printf '%s\n' leanprover/lean4:v4.24.0 > lean-toolchain
cat > lakefile.toml <<'TOML'
name = "KInfinityCoherenceBridge"
version = "0.1.0"
[[lean_lib]]
name = "UpstreamKInfinity"
[[lean_lib]]
name = "Solution"
[[lean_lib]]
name = "JointAdmissibility"
[[lean_lib]]
name = "PathRealization"
[[lean_lib]]
name = "KInfinityBridge"
[[lean_lib]]
name = "ArchivedSpan"
[[lean_lib]]
name = "PaperWitness"
[[lean_lib]]
name = "ArchivedModel"
TOML
python3 - "$repo" "$here" "$work/source" <<'PY'
from pathlib import Path
import sys
repo, here, upstream = map(Path, sys.argv[1:])
todo = ["HigherLambdaModel.KInfinity.ContinuousSemantics",
        "HigherLambdaModel.KInfinity.Examples"]
seen = set()
while todo:
    mod = todo.pop()
    if mod in seen:
        continue
    seen.add(mod)
    rel = Path(mod.replace(".", "/") + ".lean")
    src = (upstream / rel).read_text()
    for line in src.splitlines():
        if line.startswith("import HigherLambdaModel"):
            todo.extend(line.split()[1:])
    dest = Path(str(rel).replace("HigherLambdaModel", "UpstreamKInfinity"))
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(src.replace("HigherLambdaModel", "UpstreamKInfinity"))

def lean424(src):
    text = src.read_text()
    text = "\n".join(line.removeprefix("public ")
                    for line in text.splitlines()
                    if line not in ("module", "@[expose] public section",
                                    "set_option backward.proofsInPublic true",
                                    "set_option backward.isDefEq.respectTransparency false",
                                    "set_option linter.defProp false")) + "\n"
    # Lean 4.24 spells these same commands differently. The one dsimp step
    # makes the congrArg redex explicit before rewriting in the older elaborator.
    text = text.replace("using!", "using").replace("ite_eq_left ", "if_pos ").replace("ite_eq_right ", "if_neg ")
    if src.name == "Solution.lean":
        line = "  have h := congrArg (fun f => K.app (K.app f a) b) same\n"
        assert text.count(line) == 1
        text = text.replace(line, line + "  dsimp only at h\n")
    Path(src.name).write_text(text)
for filename in ("Solution.lean", "JointAdmissibility.lean", "PathRealization.lean"):
    lean424(repo / filename)
for filename in ("KInfinityBridge.lean", "PaperWitness.lean", "ArchivedSpan.lean", "ArchivedModel.lean"):
    lean424(here / filename)
PY
lean --version | grep -F 'version 4.24.0'
lake build KInfinityBridge ArchivedModel 2>&1 | tee bridge-audit.log
if grep -qE 'sorryAx|declaration uses.*sorry' bridge-audit.log; then
  echo "Unacceptable proof dependency" >&2
  exit 1
fi
